class Automato:
    def __init__(self, alf, est, trans, inicial, finais, eh_afnd=True):
        self.alf, self.est = set(alf), set(est)
        self.trans, self.inicial = dict(trans), inicial
        self.finais, self.eh_afnd = set(finais), eh_afnd

    def validar(self, w):
        if not self.eh_afnd:
            e = self.inicial
            for s in w:
                e = self.trans.get((e, s))
                if e is None: return False
            return e in self.finais

        atuais = {self.inicial}
        for s in w:
            prox = set()
            for e in atuais:
                d = self.trans.get((e, s), ())
                prox.update((d,) if isinstance(d, str) else d)
            atuais = prox
        return any(e in self.finais for e in atuais)

    def conv_AFN_AFD(self):
        if not self.eh_afnd: return self
        ini = frozenset([self.inicial])
        fila, vis = [ini], set()
        est, fins, trans = {ini}, set(), {}

        while fila:
            C = fila.pop(0)
            if C in vis: continue
            vis.add(C)
            if any(e in self.finais for e in C): fins.add(C)

            for a in self.alf:
                nxt = set()
                for e in C:
                    d = self.trans.get((e, a), ())
                    nxt.update((d,) if isinstance(d, str) else d)
                if nxt:
                    nxt = frozenset(nxt)
                    trans[(C, a)] = nxt
                    if nxt not in vis: fila.append(nxt)
                    est.add(nxt)

        return Automato(self.alf, est, trans, ini, fins, eh_afnd=False)

    def minimizar_AFD(self):
        if self.eh_afnd:
            raise ValueError("Minimização só pode ser feita em AFD.")

        alcan, fila = set(), [self.inicial]
        while fila:
            e = fila.pop(0)
            if e in alcan: continue
            alcan.add(e)
            for a in self.alf:
                d = self.trans.get((e, a))
                if d is not None and d not in alcan:
                    fila.append(d)

        F = self.finais & alcan
        NF = alcan - F
        P = [g for g in (F, NF) if g]

        mudou = True
        while mudou:
            mudou, novoP = False, []
            for grupo in P:
                classes = {}
                for e in grupo:
                    ass = tuple(
                        next((i for i, g in enumerate(P) if self.trans.get((e, a)) in g), None)
                        for a in self.alf
                    )
                    classes.setdefault(ass, set()).add(e)
                if len(classes) > 1:
                    mudou = True
                    novoP.extend(classes.values())
                else:
                    novoP.append(grupo)
            P = novoP

        rep = {}
        est2, fins2 = set(), set()
        for i, grupo in enumerate(P):
            nome = f"P{i}"
            est2.add(nome)
            for e in grupo: rep[e] = nome
            if grupo & self.finais: fins2.add(nome)

        ini2 = rep[self.inicial]
        trans2 = {}
        for grupo in P:
            e0 = next(iter(grupo))
            r = rep[e0]
            for a in self.alf:
                d = self.trans.get((e0, a))
                if d is not None:
                    trans2[(r, a)] = rep[d]

        return Automato(self.alf, est2, trans2, ini2, fins2, eh_afnd=False)

    def mostrar_tabela(self):
        def fmt(e):
            if isinstance(e, (set, frozenset)):
                return "{" + ",".join(sorted(map(str, e))) + "}" if e else "∅"
            return str(e)

        ests, alfs = sorted(self.est, key=fmt), sorted(self.alf, key=str)
        titulo = "AFND" if self.eh_afnd else "AFD"
        print(f"\n=== TABELA DE TRANSIÇÕES ({titulo}) ===")
        print("Legenda: → = inicial, ★ = final")

        rows = [["Estado"] + [str(a) for a in alfs]]
        for e in ests:
            mark = ("→" if e == self.inicial else "") + ("★" if e in self.finais else "")
            row = [mark + fmt(e)]
            for a in alfs:
                d = self.trans.get((e, a))
                if d is None:
                    row.append("—")
                elif self.eh_afnd and not isinstance(d, str):
                    row.append("{" + ",".join(sorted(map(str, d))) + "}")
                else:
                    row.append(fmt(d))
            rows.append(row)

        w = [max(len(r[i]) for r in rows) for i in range(len(rows[0]))]
        pr = lambda r: print(" | ".join(r[i].ljust(w[i]) for i in range(len(r))))
        pr(rows[0]); print("-+-".join("-" * x for x in w))
        for r in rows[1:]: pr(r)

    def mostrar(self):
        print("\n=== AUTÔMATO ===")
        print("Tipo:", "AFND" if self.eh_afnd else "AFD")
        print("Alfabeto:", sorted(map(str, self.alf)))
        print("Estados:", sorted(map(str, self.est)))
        print("Inicial:", self.inicial)
        print("Finais:", sorted(map(str, self.finais)))
        for (e, a), d in sorted(self.trans.items(), key=lambda x: (str(x[0][0]), str(x[0][1]))):
            print(f"  δ({e},{a}) = {d}")


class Gramatica:
    def __init__(self, variaveis, terminais, producoes, inicial):
        self.V, self.Sigma = set(variaveis), set(terminais)
        self.P, self.S = producoes, inicial

    def _tokens(self, s):
        if s == "": return []
        ok = self.V | self.Sigma
        return None if any(ch not in ok for ch in s) else list(s)

    def validar_simbolos(self):
        erros = []
        for A, alts in self.P.items():
            if A not in self.V: erros.append(f"Lado esquerdo '{A}' não está em V.")
            for alt in alts:
                if self._tokens(alt) is None:
                    erros.append(f"Produção inválida: {A} -> {alt} (símbolo fora de V∪Σ)")
        return (not erros), erros

    def _eh_linear(self, lado):
        for A, alts in self.P.items():
            for alt in alts:
                t = self._tokens(alt)
                if t is None: return False
                if not t: continue
                vars_ = [x for x in t if x in self.V]
                if len(vars_) > 1: return False
                if len(vars_) == 1:
                    if lado == "dir" and t[-1] not in self.V: return False
                    if lado == "esq" and t[0] not in self.V: return False
                parte = (t[:-1] if (lado == "dir" and t[-1] in self.V) else
                         t[1:]  if (lado == "esq" and t[0] in self.V) else t)
                if any(x not in self.Sigma for x in parte): return False
        return True

    def tipo(self):
        ok, _ = self.validar_simbolos()
        return "GR" if ok and (self._eh_linear("dir") or self._eh_linear("esq")) else "GLC"

    def para_afnd(self):
        if self.tipo() != "GR":
            raise ValueError("A gramática não é GR (regular).")

        eh_dir, eh_esq = self._eh_linear("dir"), self._eh_linear("esq")
        estados = set(self.V)

        F = "F"
        while F in estados: F += "_"
        estados.add(F)

        trans, finais, mid = {}, set(), 0

        def add(o, a, d):
            trans.setdefault((o, a), ())
            if d not in trans[(o, a)]:
                trans[(o, a)] = tuple(trans[(o, a)]) + (d,)

        def novo_mid():
            nonlocal mid
            mid += 1
            m = f"M{mid}"
            while m in estados:
                mid += 1
                m = f"M{mid}"
            estados.add(m)
            return m

        for A, alts in self.P.items():
            for alt in alts:
                t = self._tokens(alt)
                if t is None:
                    raise ValueError(f"Produção inválida: {A} -> {alt}")
                if not t:
                    finais.add(A); continue

                if eh_dir:
                    var = t[-1] if t[-1] in self.V else None
                    termos = t[:-1] if var else t
                    dest = var if var else F
                    o = A
                    for i, a in enumerate(termos):
                        if i == len(termos) - 1: add(o, a, dest)
                        else:
                            m = novo_mid(); add(o, a, m); o = m

                elif eh_esq:
                    var = t[0] if t[0] in self.V else None
                    termos = t[1:] if var else t
                    o, dest = (var, A) if var else (A, F)
                    for i, a in enumerate(termos):
                        if i == len(termos) - 1: add(o, a, dest)
                        else:
                            m = novo_mid(); add(o, a, m); o = m

                else:
                    raise ValueError("Não foi possível determinar direita/esquerda-linear.")

        finais.add(F)
        return Automato(self.Sigma, estados, trans, self.S, finais, eh_afnd=True)

    def mostrar(self):
        print("\n=== GRAMÁTICA ===")
        print("Tipo:", self.tipo())
        print("V:", sorted(map(str, self.V)))
        print("Σ:", sorted(map(str, self.Sigma)))
        print("S:", self.S)
        ok, erros = self.validar_simbolos()
        if not ok:
            print("⚠️ Erros:")
            for e in erros: print(" -", e)
        for A in self.P:
            print(f"{A} -> " + " | ".join(self.P[A]))


def _split_csv(s): return [x.strip() for x in s.split(",") if x.strip()]
def _input_set(msg): return set(_split_csv(input(msg).strip()))

def ler_automato(eh_afnd):
    print("\n--- Leitura de", ("AFND" if eh_afnd else "AFD"), "---")
    est = _input_set("Estados (q0,q1,...): ")
    alf = _input_set("Alfabeto (a,b,...): ")
    ini = input("Inicial: ").strip()
    fins = _input_set("Finais: ")
    if ini not in est:
        print("⚠️ Inicial não estava em estados. Adicionando.")
        est.add(ini)

    print("\nTransições (Enter vazio encerra):")
    print(" AFND: q0,a=q0|q1  |  AFD: q0,a=q1\n")
    trans = {}
    while True:
        linha = input("> ").strip()
        if not linha: break
        try:
            esq, dir_ = linha.split("=")
            e, a = [x.strip() for x in esq.split(",")]
            est.add(e); alf.add(a)
            if eh_afnd:
                ds = [d.strip() for d in dir_.split("|") if d.strip()]
                if not ds: raise ValueError("Sem destinos.")
                for d in ds: est.add(d)
                trans[(e, a)] = tuple(ds)
            else:
                d = dir_.strip()
                if not d: raise ValueError("Destino vazio.")
                est.add(d); trans[(e, a)] = d
        except Exception as ex:
            print("❌ Linha inválida:", ex)

    return Automato(alf, est, trans, ini, fins, eh_afnd=eh_afnd)

def ler_gramatica():
    print("\n--- Leitura de Gramática ---")
    V = _input_set("Variáveis V (S,A,B): ")
    Sigma = _input_set("Terminais Σ (a,b): ")
    S = input("Inicial S: ").strip()
    if S not in V:
        print("⚠️ Inicial não estava em V. Adicionando.")
        V.add(S)

    print("\nProduções: S->aA|b|ε  (Enter vazio encerra)\n")
    P = {}
    while True:
        linha = input("> ").strip()
        if not linha: break
        try:
            esq, dir_ = linha.split("->")
            A = esq.strip(); V.add(A)
            alts = [("" if x.strip() in ("ε", "eps", "EPS") else x.strip())
                    for x in dir_.split("|")]
            P.setdefault(A, [])
            for alt in alts:
                if alt not in P[A]: P[A].append(alt)
        except Exception as ex:
            print("❌ Produção inválida:", ex)

    return Gramatica(V, Sigma, P, S)

def menu():
    A = None
    G = None
    while True:
        print("\n==============================")
        print("1) Ler AFD")
        print("2) Ler AFND")
        print("3) Validar palavra w")
        print("4) AFND -> AFD")
        print("5) Minimizar AFD")
        print("6) Mostrar autômato")
        print("7) Ler Gramática")
        print("8) Mostrar Gramática")
        print("9) GR -> AFD")
        print("0) Sair")
        op = input("Escolha: ").strip()

        if op == "1": A = ler_automato(False); print("✅ AFD carregado.")
        elif op == "2": A = ler_automato(True);  print("✅ AFND carregado.")
        elif op == "3":
            if not A: print("❌ Nenhum autômato."); continue
            w = input("w (Enter = vazio): ")
            print("Aceita?", A.validar(w))
        elif op == "4":
            if not A: print("❌ Nenhum autômato."); continue
            if not A.eh_afnd: print("⚠️ Já é AFD."); continue
            A = A.conv_AFN_AFD()
            print("✅ Convertido para AFD."); A.mostrar_tabela()
        elif op == "5":
            if not A: print("❌ Nenhum autômato."); continue
            if A.eh_afnd: print("❌ Só minimiza AFD. Converta antes."); continue
            A = A.minimizar_AFD()
            print("✅ Minimizado.")
        elif op == "6":
            if not A: print("❌ Nenhum autômato."); continue
            A.mostrar_tabela()
        elif op == "7": G = ler_gramatica(); print("✅ Gramática carregada.")
        elif op == "8":
            if not G: print("❌ Nenhuma gramática."); continue
            G.mostrar()
        elif op == "9":
            if not G: print("❌ Nenhuma gramática."); continue
            try:
                A = G.para_afnd().conv_AFN_AFD()
                print("✅ GR -> AFD feito."); A.mostrar_tabela()
            except Exception as ex:
                print("❌ Falha:", ex)
        elif op == "0": break
        else: print("❌ Opção inválida.")

if __name__ == "__main__":
    menu()