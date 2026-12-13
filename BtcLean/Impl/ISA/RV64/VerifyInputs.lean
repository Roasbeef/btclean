import BtcLean.Impl.ISA.RV64.VerifyPairs
import BtcLean.Impl.ISA.RV64.EvalEmpty

/-!
  # The called interpreter's read-only inputs

  VerifyScript and EvalScript use the same stack canary. Two calls
  share the interpreter's guard words and code. Each receives a
  distinct execution data object and the caller's error pointer.

  Checked claims:
  * Both linked loads of the canary pointer use the same slot.
  * The interpreter images, guard values and both empty script headers
    survive changes within the verifier's footprint.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory}
  {sp err base guard canary a : Word}

/-- The canary pointer slot is shared between the enclosing call and
both base-version evaluations. -/
theorem same_cell (bias : Word) :
    bias + coreRV64VerifyScriptBase + 0x6b6b06#64 =
    bias + coreRV64EvalScriptBase + 0x6bba48#64 := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  rfl

/-- A live word outside the two stack frames and optional error slot. -/
def Constant (p : Permissions) (m : Memory) (sp err a v : Word) : Prop :=
  DataAccess p.readable a 8 ∧ readLE m a 8 = v ∧ Outside sp err a 8

/-- The four-byte size and embedded storage of an empty Core script
are outside both activation records and the optional error slot. -/
def EmptyScript (p : Permissions) (m : Memory) (sp err a : Word) : Prop :=
  Eval.Empty p m (child sp) a ∧ Outside sp err a 32

/-- A disjoint range has disjoint fields. -/
theorem Outside.field {n : Nat} (h : Outside sp err a n) (off width : Nat)
    (fits : off + width ≤ n) : Outside sp err (a + BitVec.ofNat 64 off) width :=
  ⟨h.1.field off width fits, h.2.1.field off width fits,
    fun nz => (h.2.2 nz).field off width fits⟩

/-- The interpreter sees the original empty header after the verifier's writes. -/
theorem EmptyScript.after (h : EmptyScript p m sp err a) (kept : Preserved sp err m heap) :
    EmptyScript p heap sp err a := by
  obtain ⟨⟨access, apart, size⟩, safe⟩ := h
  refine ⟨⟨access, apart, ?_⟩, safe⟩
  have same : readLE heap (a + 28) 4 = readLE m (a + 28) 4 :=
    kept _ _ (safe.field 28 4 (by decide))
  rw [same]
  exact size

/-- The interpreter's images, statics, canary and output permissions
as supplied to VerifyScript. -/
structure Environment (p : Permissions) (m : Memory) (base sp err guard canary : Word) : Prop where
  /-- The complete interpreter is loaded with initialized static objects. -/
  warm : Eval.Warm p m base (child sp)
  /-- The interpreter text is read-only across both calls. -/
  text : Outside sp err base coreRV64EvalScript.size
  /-- The helper is also separate from the caller's outputs. -/
  helper : Outside sp err (base + 0x20f40a) coreRV64GuardAcquire.size
  /-- The four initialized bytes survive the caller's writes. -/
  statics : ∀ off ∈ ([0x6c8178, 0x6c8188, 0x6c8198, 0x6c81a0] : List Word),
    Outside sp err (base + off) 1
  /-- The guard slot points at the actual canary. -/
  ptr : Constant p m sp err (base + 0x6bba48#64) guard
  /-- The canary is readable and separate. -/
  value : Constant p m sp err guard canary
  /-- A non-null error field is writable outside both frames. -/
  status : err ≠ 0 → DataAccess p.writable err 4 ∧
    DisjointRead err 4 sp 720 ∧ DisjointRead err 4 (child sp) 1744

/-- The same interpreter can be called after any effects inside the
verifier's stack frames and error field. -/
theorem Environment.after (h : Environment p m base sp err guard canary)
    (kept : Preserved sp err m heap) : Environment p heap base sp err guard canary := by
  have init {off : Word} (safe : Outside sp err (base + off) 1)
      (old : Eval.Initialized p m (child sp) (base + off)) :
      Eval.Initialized p heap (child sp) (base + off) :=
    ⟨old.1, old.2.1, fun eq => old.2.2 ((kept _ _ safe).symm.trans eq)⟩
  have stable {addr v : Word} (old : Constant p m sp err addr v) :
      Constant p heap sp err addr v :=
    ⟨old.1, (kept _ _ old.2.2).trans old.2.1, old.2.2⟩
  refine ⟨?_, h.text, h.helper, h.statics, stable h.ptr, stable h.value, h.status⟩
  exact ⟨kept.mapped h.text h.warm.text, h.warm.exec, h.warm.safe,
    kept.mapped h.helper h.warm.guard, h.warm.guardEx, h.warm.guardSafe,
    init (h.statics _ (by decide)) h.warm.zero, init (h.statics _ (by decide)) h.warm.one,
    init (h.statics _ (by decide)) h.warm.no, init (h.statics _ (by decide)) h.warm.yes⟩

end BtcLean.Impl.ISA.RV64.Verify
