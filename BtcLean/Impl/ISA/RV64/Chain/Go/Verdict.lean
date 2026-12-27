import BtcLean.Impl.ISA.RV64.Chain.Go.Given

/-!
  # The error that a check of btcd returns

  A check returns an interface value of two words. It is nil if the check
  passes. Otherwise it holds a new `blockchain.RuleError`, which starts with the
  code of the broken rule.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The address of the method table of `blockchain.RuleError` as an error. -/
abbrev ruleErrorTable : Word := 0x5d5068#64

/-- The size of the new object that holds the error. -/
def errorSize : Option Nat → Nat
  | none => 0
  | some _ => 24

/-- The registers `q` return nil or a RuleError with this code. -/
structure Verdict (G : Program) (m heap : Memory) (q : Nat → Word) (e : Option Nat) : Prop where
  /-- The type of the error, or zero. -/
  type : q 10 = if e = none then 0#64 else ruleErrorTable
  /-- The error is a new object. -/
  fresh : Fresh G m heap [] (q 11, errorSize e)
  /-- The caller may use it. -/
  own : Owned G.p.readable G.p.writable 8 (q 11, errorSize e)
  /-- It has the code. -/
  code : ∀ c, e = some c → readLE heap (q 11) 8 = BitVec.ofNat 64 c
  /-- Without an error, both words are zero. -/
  nil : e = none → q 11 = 0#64

variable {G : Program} {m heap : Memory} {q : Nat → Word} {c : Nat}

/-- No error. -/
theorem Verdict.pass (one : q 10 = 0#64) (two : q 11 = 0#64) : Verdict G m heap q none where
  type := one
  fresh _ hit := absurd hit (Nat.not_lt_zero _)
  own := two ▸ owned_empty 8
  code _ no := by cases no
  nil _ := two

/-- An error. -/
theorem Verdict.fail (type : q 10 = ruleErrorTable) (fresh : Fresh G m heap [] (q 11, 24))
    (own : Owned G.p.readable G.p.writable 8 (q 11, 24))
    (code : readLE heap (q 11) 8 = BitVec.ofNat 64 c) : Verdict G m heap q (some c) where
  type := type
  fresh := fresh
  own := own
  code _ eq := by cases eq; exact code
  nil no := by cases no

end BtcLean.Impl.ISA.RV64.Go
