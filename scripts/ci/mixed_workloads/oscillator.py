def main():
    x, v, total = 1.0, 0.0, 0.0
    i = 0
    while i < 100000:
        v -= x * 0.003
        x += v * 0.003
        total += x * x
        i += 1
    print(total)


main()
