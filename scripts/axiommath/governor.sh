#!/usr/bin/env bash
# Memory governor for a long AxiomMath build (`lake build SpacesVerified`) on a 16 GB machine.
#
#   nohup setsid scripts/axiommath/governor.sh [log file] > /dev/null 2>&1 < /dev/null &
#
# Every 15 s: when available memory (MemAvailable) is below 4 GB and two or more `lean` processes
# run, it pauses (SIGSTOP) the youngest running `lean` process above 1.5 GB resident other than the
# largest; when available memory is above 7 GB, or no `lean` process runs, it resumes (SIGCONT)
# the oldest paused one.  Lake has no timeout on its jobs, so a paused module just finishes later.
# This stops several memory-heavy modules from thrashing in swap together (seen in wave 10: 49 %
# I/O wait, memory pressure ~40 %, brought to ~0 by this).  Stop it with `pkill -f governor.sh`
# after the build, and check that no `lean` process is left in state `T` (`ps -eo pid,stat,args`).
# Default log: /tmp/axiommath-governor.log (one line per pause or resume).
log=${1:-/tmp/axiommath-governor.log}
while true; do
  avail=$(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo)
  # running lean processes: pid elapsed-seconds rss-MB, largest first
  mapfile -t run < <(ps -eo pid,stat,etimes,rss,args | awk '$5 ~ /bin\/lean$/ && $2 !~ /^T/ {print $1, $3, int($4/1024)}' | sort -k3 -nr)
  # paused lean processes, oldest first
  mapfile -t stopped < <(ps -eo pid,stat,etimes,args | awk '$4 ~ /bin\/lean$/ && $2 ~ /^T/ {print $1, $3}' | sort -k2 -nr | awk '{print $1}')
  if [ ${#run[@]} -ge 2 ] && [ "$avail" -lt 4000 ]; then
    victim=$(printf '%s\n' "${run[@]:1}" | awk '$3>1500' | sort -k2 -n | head -1 | awk '{print $1}')
    [ -n "$victim" ] && kill -STOP "$victim" && echo "$(date -u +%H:%M:%S) stop $victim avail=$avail" >> "$log"
  elif [ ${#stopped[@]} -ge 1 ] && { [ "$avail" -gt 7000 ] || [ ${#run[@]} -eq 0 ]; }; then
    kill -CONT "${stopped[0]}" && echo "$(date -u +%H:%M:%S) cont ${stopped[0]} avail=$avail" >> "$log"
  fi
  sleep 15
done
