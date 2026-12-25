import BtcLean.Impl.ISA.X86.InterpreterTapSigningRuns

/-!
  # The facts of a tapscript call in memory with the same execution data

  `TapSigning` and `TapEntry` read only the 121 bytes of the execution data.
  So they hold in every memory with the same bytes there, for every call with
  the same checker, execution data, status word and output hash.

  Checked claims:
  * `TapSigning.bytes`: the checker objects move to such a memory and call.
  * `TapEntry.bytes`: so do the budget and the field of the output hash.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context SpendContext)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {a : Word} {E E' : EvalCall} {P : SchnorrPlaces}
  {ctx : SpendContext} {input : TxIn} {output : TxOut} {annex : Option (List UInt8)}
  {leaf : Hash256} {c : Context} {encode : Point → Vector UInt8 64} {weight : Int}

/-- A field of the execution data reads the same. -/
private theorem field_same (same : ∀ x, Hits (a, 121) x → heap x = m x) (o : Word) (n : Nat)
    (fit : o.toNat + n ≤ 121) : readLE heap (a + o) n = readLE m (a + o) n :=
  sameRead fun x hit => same x (Part.at_ (s := (a, 121)) o n fit x hit)

/-- So does a list of bytes in it. -/
private theorem bytes_same (same : ∀ x, Hits (a, 121) x → heap x = m x) (o len : Word)
    (fit : o.toNat + len.toNat ≤ 121) :
    ShaReply.argument heap (a + o) len = ShaReply.argument m (a + o) len :=
  sameArgument fun x hit => same x (Part.at_ (s := (a, 121)) o len.toNat fit x hit)

/-- The checker objects hold in a memory with the same execution data. -/
theorem TapSigning.bytes
    (h : TapSigning p H lib S base m E P ctx input output annex leaf c encode)
    (same : ∀ x, Hits (E.exec, 121) x → heap x = m x) (checker : E'.checker = E.checker)
    (execAt : E'.exec = E.exec) (single : E'.single = E.single) :
    TapSigning p H lib S base heap E' P ctx input output annex leaf c encode := by
  refine ⟨h.curve, h.checker, h.this.trans checker.symm, h.spend, execAt ▸ h.even, ?_, ?_, ?_,
    ?_, fun a some => ?_, ?_, single ▸ h.single⟩ <;> rw [execAt]
  · have := field_same same 0#64 1 (by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    exact h.hashed
  · rw [bytes_same same 1#64 32#64 (by decide)]
    exact h.hash
  · rw [field_same same 40#64 1 (by decide)]
    exact h.checked
  · rw [field_same same 41#64 1 (by decide)]
    exact h.present
  · rw [bytes_same same 42#64 32#64 (by decide)]
    exact h.annexed a some
  · rw [field_same same 74#64 1 (by decide)]
    exact h.init

/-- So do the budget and the field of the output hash. -/
theorem TapEntry.bytes (h : TapEntry m E weight)
    (same : ∀ x, Hits (E.exec, 121) x → heap x = m x) (execAt : E'.exec = E.exec)
    (errAt : E'.err = E.err) (single : E'.single = E.single) : TapEntry heap E' weight := by
  refine ⟨execAt ▸ errAt ▸ h.err, ?_, fun hash is => ?_⟩
  · rw [execAt, field_same same 80#64 8 (by decide)]
    exact h.budget
  · rw [execAt, field_same same 120#64 1 (by decide), bytes_same same 88#64 32#64 (by decide)]
    exact h.filled hash (single ▸ is)

end BtcLean.Impl.ISA.X86.Interpreter
