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

/-- The registers `q` return nil or a RuleError with this code. -/
def Verdict (G : Program) (m heap : Memory) (q : Nat → Word) : Option Nat → Prop
  | none => q 10 = 0#64 ∧ q 11 = 0#64
  | some code => q 10 = ruleErrorTable ∧ Fresh G m heap [] (q 11, 24) ∧
      Owned G.p.readable G.p.writable 8 (q 11, 24) ∧
      readLE heap (q 11) 8 = BitVec.ofNat 64 code

end BtcLean.Impl.ISA.RV64.Go
