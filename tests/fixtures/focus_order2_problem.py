TITLE = "A weak focus of order 2 in a one-parameter cubic family (test problem)"
# u' = -v + u^2 + u^3 / 2
# v' =  u + c u^2 + c u v
# The first focal value is eta_1 = (3 - 4 c - 2 c^2) / 4, which vanishes at c = (sqrt(10) - 2) / 2.
UNKNOWNS = ["c"]
CENTER = {"c": "0.58113883008418966599944677221635926685977756966260841342875242639629"}
RADIUS = Fr(1, 10 ** 40)

def field(P, n):
    zero = AD.c(0, n)
    F = {2: [AD.c(1, n), zero, zero], 3: [AD.c(Fr(1, 2), n), zero, zero, zero]}
    G = {2: [P["c"], P["c"], zero], 3: [zero, zero, zero, zero]}
    return F, G, (Fr(0), Fr(-1), Fr(1))

def checks(box):
    # an example of a problem-specific condition: the parameter stays in (1/2, 3/5)
    c = box["c"]
    return [("1/2 < c < 3/5", (c - Fr(1, 2)).pos() and (c - Fr(3, 5)).neg())]
