-- Universe levels, defined in BasicAST.v

level : Type

-- Raw terms of the dependent type theory of the report DTT/doc.tex.
-- Introductions and eliminations carry level and type annotations.
-- The recursor takes its principal argument first, as in the report:
-- rec l P t a b stands for rec^l_{z.P}(t, a, x.y.b).

term(var) : Type

Sort : level -> term

Pi : level -> level -> term -> (bind term in term) -> term
lam : level -> level -> term -> (bind term in term) -> (bind term in term) -> term
app : level -> level -> term -> (bind term in term) -> term -> term -> term

Sigma : level -> level -> term -> (bind term in term) -> term
pair : level -> level -> term -> (bind term in term) -> term -> term -> term
pi1 : level -> level -> term -> (bind term in term) -> term -> term
pi2 : level -> level -> term -> (bind term in term) -> term -> term

Unit : level -> term
star : level -> term

Nat : term
zero : term
succ : term -> term
rec : level -> (bind term in term) -> term -> term -> (bind term , term in term) -> term
