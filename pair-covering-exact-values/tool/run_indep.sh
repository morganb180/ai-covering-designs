python3 -c "import json;[print(*x) for x in json.load(open('keep_step1.json'))]" | while read v k U; do b=$((U-1)); echo "=== $v $k $b"; python3 indep_check.py $v $k $b | tail -2; done
