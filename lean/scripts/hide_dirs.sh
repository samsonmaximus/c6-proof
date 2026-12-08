#!/bin/bash
# hide_dirs.sh DIR [DIR ...] -- CMD [ARGS ...]        (lane L-REBUILD)
#
# Runs CMD in a private mount namespace in which every existing DIR is covered by an empty tmpfs, so
# that any read of a file below DIR fails with "No such file or directory" instead of silently
# succeeding.  Used to demonstrate that the rebuild of the Lean proof from a fresh clone
# (scripts/rebuild_from_clone.sh) does not read another checkout or an old build on the same machine:
#
#   lean/scripts/hide_dirs.sh /path/to/old/workspace /path/to/old/scratch -- lean/scripts/rebuild_from_clone.sh all
#
# Needs root (unshare --mount).  The namespace ends with CMD; the mounts are not visible outside it.
# Hard links into a hidden directory keep working (they are the same inodes under another name).
set -e
dirs=()
while [ $# -gt 0 ] && [ "$1" != "--" ]; do dirs+=("$1"); shift; done
[ "$1" = "--" ] || { echo "usage: hide_dirs.sh DIR... -- CMD ARGS..." >&2; exit 2; }
shift
export HIDE_DIRS_LIST="${dirs[*]}"
exec unshare --mount bash -c '
  for d in $HIDE_DIRS_LIST; do
    if [ -d "$d" ]; then mount -t tmpfs -o ro,size=64k,mode=000 none "$d" || exit 3; fi
  done
  exec "$@"' hide_dirs "$@"
