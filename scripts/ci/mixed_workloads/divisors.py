def main():
    total = 0
    i = 1
    while i <= 50000:
        a, b = 65535, i
        while b > 0:
            a, b = b, a % b
        total += a
        i += 1
    print(total)


main()
