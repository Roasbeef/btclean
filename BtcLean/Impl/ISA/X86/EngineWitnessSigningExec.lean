import BtcLean.Impl.ISA.X86.EngineResponderRegions
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.Spend.TxBuffers

/-!
  # Permission for the linked digest code

  Checked claims:
  * The only added executable bytes belong to Reset, Sum and Write.
  * All previous data permissions and checked traces survive.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

/-- The three linked digest routines occupy only their measured bytes. -/
def HashText (a : Word) : Prop :=
  (btcdAMD64ShaResetBase.toNat ≤ a.toNat ∧
    a.toNat < btcdAMD64ShaResetBase.toNat + btcdAMD64ShaReset.size) ∨
  (btcdAMD64ShaSumBase.toNat ≤ a.toNat ∧
    a.toNat < btcdAMD64ShaSumBase.toNat + btcdAMD64ShaSum.size) ∨
  (btcdAMD64ShaWriteBase.toNat ≤ a.toNat ∧
    a.toNat < btcdAMD64ShaWriteBase.toNat + btcdAMD64ShaWrite.size)

/-- The extension grants execution only for digest text disjoint
from writes. Both data predicates remain identical. -/
def hashAccess (p : Permissions) : Permissions where
  executable a := p.executable a ∨ HashText a ∧ ¬p.writable a
  readable := p.readable
  writable := p.writable
  protectedCode := by
    rintro a (old | fresh) store
    · exact p.protectedCode a old store
    exact fresh.2 store

/-- The new mapping retains every earlier permission. -/
theorem hashAccess_prior (p : Permissions) : p.Within (hashAccess p) :=
  ⟨fun _ seen => .inl seen, fun _ seen => seen, fun _ seen => seen⟩

/-- The same steps remain checked in the extended view of any
stage, including each individual transaction allocation. -/
theorem hashAccess_trace (checked : CheckedTrace p s t) : CheckedTrace (hashAccess p) s t := by
  induction checked with
  | refl => exact .refl
  | tail _ last ih =>
    obtain ⟨op, n, dec, pos, text, ok, step, user⟩ := last
    refine ih.tail ⟨op, n, dec, pos, text.mono (fun _ seen => ⟨seen.1, .inl seen.2⟩),
      ?_, step, user⟩
    cases op <;> exact ok

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
