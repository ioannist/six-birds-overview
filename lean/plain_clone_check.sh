#!/usr/bin/env bash
set -euo pipefail

usage() {
    printf 'Usage: L4_REVIEW_PARENT=<scratch directory> %s [UNIT=<id> | CLAIM=<id> | PROJECT=<id> | --foundations-i]\n' "${0##*/}"
}

scope=()
for argument in "${UNIT:+UNIT=$UNIT}" "${CLAIM:+CLAIM=$CLAIM}" "${PROJECT:+PROJECT=$PROJECT}" "$@"; do
    [[ -n "$argument" ]] || continue
    case "$argument" in
        UNIT=?*) scope+=(--unit "${argument#*=}") ;;
        CLAIM=?*) scope+=(--claim "${argument#*=}") ;;
        PROJECT=?*) scope+=(--project "${argument#*=}") ;;
        --foundations-i) scope+=(--project z18365948-76fa333b) ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
if ((${#scope[@]})); then
    command=(/usr/bin/python3 -B lean/verify.py --no-timeout "${scope[@]}")
else
    command=(/usr/bin/make verify L4_NO_TIMEOUT=1)
    printf '%s\n' 'WARNING: FULL TRACED AUDIT. Budget about three days and 150 GB for the serial run.' \
        'Use make checks to choose a unit and audit it with UNIT=<id>.' >&2
fi

repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
bwrap_bin=${BWRAP:-$HOME/.local/bin/bwrap}
elan_dir=${ELAN_HOME:-$HOME/.elan}
review_parent=${L4_REVIEW_PARENT:-}
[[ -d "$review_parent" ]] || { echo 'Set L4_REVIEW_PARENT to an existing scratch directory.' >&2; exit 2; }
[[ -x "$bwrap_bin" && -d "$elan_dir" ]] || { echo 'bwrap or elan home is unavailable' >&2; exit 1; }
review_dir=$(mktemp -d "$review_parent/six-birds-l4.XXXXXXXX")
checkout=$review_dir/clone
cache_dir=${L4_CACHE_DIR:-$review_dir/cache}
mkdir -p -- "$cache_dir" "$review_dir/trace"

git clone --no-local --no-tags -- "$repo_root" "$checkout"
head_commit=$(git -C "$repo_root" rev-parse HEAD)
[[ $(git -C "$checkout" rev-parse HEAD) == "$head_commit" ]]
[[ -f "$checkout/lean/verify.py" && -f "$checkout/lean/audit_trace.py" ]] || {
    echo 'The L4 scripts are absent from the cloned HEAD' >&2
    exit 1
}
printf 'L4 review clone %s at %s\n' "$head_commit" "$checkout"

bindings=(--ro-bind /usr /usr --dev /dev --proc /proc --tmpfs /tmp --tmpfs /reviewer
          --bind "$checkout" /clone --bind "$elan_dir" /elan --bind "$cache_dir" /cache
          --bind "$review_dir/trace" /trace)
for system_path in /bin /sbin /lib /lib32 /lib64; do
    if [[ -L $system_path ]]; then
        bindings+=(--symlink "$(readlink -- "$system_path")" "$system_path")
    elif [[ -d $system_path ]]; then
        bindings+=(--ro-bind "$system_path" "$system_path")
    fi
done
for system_path in /etc/ssl /etc/pki /etc/resolv.conf /etc/hosts /etc/nsswitch.conf /etc/ld.so.cache \
                   /etc/localtime /etc/passwd /etc/group /etc/host.conf /etc/gai.conf \
                   /sys/devices/system/cpu /sys/fs/cgroup; do
    if [[ -e $system_path ]]; then
        bindings+=(--ro-bind "$system_path" "$system_path")
    fi
done

build_status=0
thread_env=()
if [[ -v L4_LEAN_THREADS ]]; then
    thread_env=(--setenv L4_LEAN_THREADS "$L4_LEAN_THREADS")
fi
"$bwrap_bin" --unshare-all --share-net --die-with-parent --new-session "${bindings[@]}" \
    --clearenv --setenv HOME /reviewer --setenv ELAN_HOME /elan --setenv XDG_CACHE_HOME /cache \
    --setenv PATH /elan/bin:/usr/bin:/bin --setenv TMPDIR /tmp --setenv LANG C.UTF-8 \
    --setenv GIT_CONFIG_NOSYSTEM 1 --setenv GIT_CONFIG_GLOBAL /dev/null "${thread_env[@]}" --chdir /clone \
    /usr/bin/strace -f -q -yy -s 65536 -o /trace/files.log \
        -e trace=%file,clone,clone3,fork,vfork,fchdir "${command[@]}" || build_status=$?
python3 -B "$checkout/lean/audit_trace.py" "$review_dir/trace/files.log"
printf 'L4 review evidence retained in %s\n' "$review_dir"
exit "$build_status"
