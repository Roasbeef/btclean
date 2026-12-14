import BtcLean.Impl.ISA.X86.EvalGuards

/-!
  # The x86-64 interpreter's base version

  The version check forms a Boolean with SETBE, SETE and a byte OR.
  It stores the low byte for the result used on the empty return path.

  Checked claims:
  * The checker word is disjoint from both version stores.
  * The base-version argument passes the check.
  * The copy of the version is zero and the saved Boolean is one.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead readLE_store32)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m : Memory}
  {base fs sp script : Word}

private def chunk := isa_region coreAMD64EvalScript 0 2048

/-- Executable bytes for version, storage and empty-stack branches. -/
def body := chunk.val

/-- The cached body is a prefix of the same linked interpreter symbol. -/
theorem body_eq : body = region coreAMD64EvalScript 0 2048 := chunk.property

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- Frame, script and thread registers at the start of the empty path. -/
def Live (sp script : Word) (r : Nat → Word) : Prop :=
  r 4 = sp ∧ r 5 = sp + 1840 ∧ r 12 = script

/-- An allowed data store cannot change any byte in an executable image. -/
theorem mapStore {a v : Word} {width : Nat} {code : Array (BitVec 8)}
    (mapped : Mapped base code m) (ex : UserSpan p.executable base code.size)
    (write : UserSpan p.writable a width) :
    Mapped base code (storeLE width m a v) := by
  intro i hi
  exact (write.store (p.protectedCode _ (ex.2 i hi).2) m v).trans (mapped i hi)

private theorem stored {v : Word} (h : v.truncate 8 = 1) (m : Memory) (a : Word) :
    readLE (storeLE 1 m a v) a 1 = 1 := by
  rw [BtcLean.Impl.Btcd.RiscV.readByte]
  simp [storeLE, h]

/-- The error slot and execution data pointer remain live in the
interpreter frame together with the saved version check result. -/
def Fields (m : Memory) (sp err data : Word) : Prop :=
  readLE m (sp + 152#64) 8 = err ∧ readLE m (sp + 80#64) 8 = data ∧
  readLE m (sp + 66#64) 1 = 1

/-- An existing postcondition can also expose the caller fields needed
by a signature check. The default projections retain the earlier API. -/
abbrev WithInputs (carry : Bool) (post extra : Prop) : Prop :=
  if carry then post ∧ extra else post

/-- The same execution supplies either projection. -/
theorem WithInputs.intro {carry : Bool} {post extra : Prop} (h : post) (args : extra) :
    WithInputs carry post extra := by
  cases carry
  · exact h
  exact ⟨h, args⟩

/-- The base version passes the combined version check and preserves
the saved stack pointer, flags and optional checker slot. The binary saves a success byte
and a copy of the version for the next size check. -/
theorem versionSlots {err data : Word} (mapped : Mapped base body m)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (live : Live sp script r)
    (errorSlot : readLE m (sp + 152#64) 8 = err) (execution : readLE m (sp + 80#64) 8 = data)
    (ver : (readLE m (sp + 172#64) 4).truncate 32 = 0)
    (ex : UserSpan p.executable base body.size) (carry : Bool := false) :
    CheckedArrives p ⟨base + 166, r, f, m, fs⟩ (fun t =>
      t.pc = base + 204 ∧ Live sp script t.regs ∧ t.fsBase = fs ∧
      Framed m t.mem sp 1784 ∧ (readLE t.mem (sp + 168#64) 4).truncate 32 = 0 ∧
      Fields t.mem sp err data ∧ readLE t.mem (sp + 160#64) 8 = readLE m (sp + 160#64) 8 ∧
      WithInputs carry (readLE t.mem (sp + 104#64) 4 = readLE m (sp + 104#64) 4)
        (readLE t.mem (sp + 72#64) 8 = readLE m (sp + 72#64) 8)) := by
  have bp := live.2.1
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot write (by decide), ?_⟩
  rw [ver]
  have first := mapStore (v := (0 : BitVec 32).zeroExtend 64) mapped ex
    (Spend.xSlot (off := 168#64) (n := 4) write (by decide))
  x86_block first
  simp (config := { decide := true }) only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  let x := r 2 &&& ~~~255 ||| 1 |||
    ((0 : BitVec 32).zeroExtend 64 &&& ~~~255 ||| 0) &&& 255
  have one : x.truncate 8 = 1 := by
    unfold x
    bv_decide
  have next := mapStore (v := x) first ex
    (Spend.xSlot (off := 66#64) (n := 1) write (by decide))
  x86_block next
  rw [one, ite_eq_right (by decide)]
  have bound : 204 < body.size := by decide +kernel
  refine ⟨(ex.2 204 bound).1, _, .refl, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
  · exact Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))
  · dsimp only
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), readLE_store32]
    rfl
  · dsimp only
    refine ⟨?_, ?_, WithInputs.intro ?_ ?_⟩
    all_goals simp (disch := decide) only [Fields, DisjointRead.read_field]
    exact ⟨errorSlot, execution, stored one _ _⟩

/-- The base version passes the combined version check. The binary saves a
success byte and a copy of the version for the next size check. -/
theorem version {err data : Word} (mapped : Mapped base body m)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (live : Live sp script r)
    (errorSlot : readLE m (sp + 152#64) 8 = err) (execution : readLE m (sp + 80#64) 8 = data)
    (ver : (readLE m (sp + 172#64) 4).truncate 32 = 0)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 166, r, f, m, fs⟩ (fun t =>
      t.pc = base + 204 ∧ Live sp script t.regs ∧ t.fsBase = fs ∧
      Framed m t.mem sp 1784 ∧ (readLE t.mem (sp + 168#64) 4).truncate 32 = 0 ∧
      Fields t.mem sp err data) := by
  obtain ⟨valid, t, run, pc, ready, thread, frame, result, args, _⟩ :=
    versionSlots (fs := fs) (f := f) mapped access write live errorSlot execution ver ex
  exact ⟨valid, t, run, pc, ready, thread, frame, result, args⟩

end BtcLean.Impl.ISA.X86.Eval
