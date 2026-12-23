export OPENBLAS_NUM_THREADS=1
for ms in 4,4,4 3,6,6 6,3,6 6,6,3 5,5,5; do
  python3 kkscan.py 4 5 5,6,7 --comps "311|311|221;32|311|311" --ms $ms --merge gen,0,1,2 --ks 1,2 --dpmax 2 --minside 16 --cap 1500 --family tang1 --maxmasks 4 > logs/c444_d5_ms${ms//,/}.log 2>&1
done
