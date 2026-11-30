"""Independently replay selected paths with GNU factor, including the slowest start."""
import random
import subprocess
import functools

@functools.cache
def step(x):
    n = 6*x + 1
    out = subprocess.check_output(['factor', str(n)],text=True)
    factors = list(map(int,out.split(':')[1].split()))
    from math import prod
    assert prod(factors) == n
    return max(factors)

def path(x):
    seen = set()
    while x not in (13,47):
        assert x not in seen
        seen.add(x)
        x = step(x)
    return len(seen),x

if __name__ == '__main__':
    print('First longest start:',path(25568927))
    # A sample independent of the enumerator's traversal order.
    rng = random.Random(392329)
    sample = [path(n) for n in rng.sample(range(1,100000001),200)]
    assert all(k<=50 and dest in (13,47) for k,dest in sample)
    print('Independent GNU factor replay:',len(sample),'additional starts')
