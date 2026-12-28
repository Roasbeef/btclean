import BtcLean.Impl.ISA.RV64.Chain.Go.RuleVerdict
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # The error that a check of btcd returns

  A check returns an interface value of two words. It is nil if the check
  passes. Otherwise it holds a new `blockchain.RuleError`, which starts with the
  code of the broken rule.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Fresh errorSize)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The address of the method table of `RuleError`. An error value with this
address in RAX is a RuleError. -/
abbrev ruleErrorTable : Word := 0xb0a5c0#64

/-- The registers `q` return nil or a RuleError with this code. -/
structure RuleVerdict (G : Program) (m heap : Memory) (q : Nat → Word) (e : Option Nat) : Prop where
  /-- The type of the error, or zero. -/
  type : q 0 = if e = none then 0#64 else ruleErrorTable
  /-- The error is a new object. -/
  fresh : Fresh G.base m heap [] (q 3, errorSize e)
  /-- The caller may use it. -/
  own : Owned (reads G.p) (writes G.p) 8 (q 3, errorSize e)
  /-- It has the code. -/
  code : ∀ c, e = some c → readLE heap (q 3) 8 = BitVec.ofNat 64 c
  /-- Without an error, both words are zero. -/
  nil : e = none → q 3 = 0#64

variable {G : Program} {m heap : Memory} {q : Nat → Word} {c : Nat}

/-- No error. -/
theorem RuleVerdict.pass (one : q 0 = 0#64) (two : q 3 = 0#64) : RuleVerdict G m heap q none where
  type := one
  fresh _ hit := absurd hit (Nat.not_lt_zero _)
  own := two ▸ owned_empty 8
  code _ no := by cases no
  nil _ := two

/-- An error. -/
theorem RuleVerdict.fail (type : q 0 = ruleErrorTable) (fresh : Fresh G.base m heap [] (q 3, 24))
    (own : Owned (reads G.p) (writes G.p) 8 (q 3, 24))
    (code : readLE heap (q 3) 8 = BitVec.ofNat 64 c) : RuleVerdict G m heap q (some c) where
  type := type
  fresh := fresh
  own := own
  code _ eq := by cases eq; exact code
  nil no := by cases no

end BtcLean.Impl.ISA.X86.Go
