export OPENBLAS_NUM_THREADS=1
while pgrep -f run_c444.sh > /dev/null; do sleep 10; done
for ms in 10,3,10 10,4,10 6,6,6 10,10,10; do
python3 kkscan.py 4 6 5,6,7 --comps "3111|222|222" --ms $ms --merge gen --ks 2 --dpmax 2 --minside 16 --cap 3000 --family tang1 --maxmasks 4 > logs/ctrl444_d6_ms${ms//,/}.log 2>&1
done
