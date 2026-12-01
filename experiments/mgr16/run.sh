#!/bin/sh
set -eu
cd "$(dirname "$0")"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 seeds.py > "$scratch/seeds"
c++ -std=c++20 -O3 -Wall -Wextra -Werror search.cpp -o "$scratch/search"

try_search() {
    if "$scratch/search" "$@"; then
        return 0
    else
        status=$?
        if [ "$status" -eq 1 ]; then return 1; fi
        exit "$status"
    fi
}

moduli="$(seq 354 -1 274) $(seq 271 -1 267)"
for modulus in $moduli; do
    if ! try_search "$modulus" < "$scratch/seeds" > "$scratch/$modulus"; then
        printf '%s unresolved\n' "$modulus" > "$scratch/$modulus"
    fi
done

for modulus in $moduli; do
    cat "$scratch/$modulus"
done | awk 'NF == 17 {
    printf "%d 16", $1
    for (i = 2; i <= NF; ++i) printf " %d", $i
    printf "\n"
}' > "$scratch/derived"

for modulus in $moduli; do
    if ! grep -q 'unresolved$' "$scratch/$modulus"; then
        cat "$scratch/$modulus"
    elif try_search "$modulus" repair < "$scratch/derived" ||
         try_search "$modulus" two-gaps < "$scratch/seeds"; then
        continue
    else
        printf '%s unresolved\n' "$modulus"
    fi
done
