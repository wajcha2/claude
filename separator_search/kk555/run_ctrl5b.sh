export OPENBLAS_NUM_THREADS=1
while pgrep -f run_ctrl5.sh > /dev/null; do sleep 10; done
for ms in 36,3,20 36,20,3 20,3,20 36,4,20; do
python3 kkscan.py 4 5 5,6,7 --comps "311|221|221" --ms $ms --merge gen --ks 2 --dpmax 2 --minside 16 --cap 3000 --maxtot 1.5e7 --family tang1 --maxmasks 4 > logs/ctrl444_d5_311_ms${ms//,/}.log 2>&1
done
