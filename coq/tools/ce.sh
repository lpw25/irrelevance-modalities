#!/bin/bash
# compile one theory file; on error show the message and source context
cd /home/user/irrelevance-modalities/coq
f=theories/$1.v
out=$(coqc -Q theories IGTT $f 2>&1)
if [ -z "$out" ]; then echo "OK $1"; exit 0; fi
echo "$out" | head -${2:-25}
ln=$(echo "$out" | grep -o 'line [0-9]*' | head -1 | awk '{print $2}')
[ -n "$ln" ] && echo "----" && sed -n "$((ln-6)),$((ln+3))p" $f | cat -n | sed "s/^ *\([0-9]*\)/$((ln-7))+\1/"
