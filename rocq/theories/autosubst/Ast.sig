-- Simple types, defined in Types.v

ty : Type

-- Raw terms of System T with products and unit.
-- Abstractions are annotated with the type of their bound variable
-- (Church style), so that every typable term has a unique type.

term(var) : Type

lam  : ty -> (bind term in term) -> term
app  : term -> term -> term

pair : term -> term -> term
pi1  : term -> term
pi2  : term -> term

star : term

zero : term
succ : term -> term
rec  : ty -> term -> term -> (bind term, term in term) -> term
