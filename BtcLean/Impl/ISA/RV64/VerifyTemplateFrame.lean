import BtcLean.Impl.ISA.RV64.VerifyTemplates
import BtcLean.Impl.ISA.RV64.VerifyNonmatching

/-!
  # Shared stack frame for the two RV64 template checks

  The witness predicate reserves 96 bytes below the verifier. P2SH
  needs only the last 32 of these. The verifier uses the first 24
  bytes of its own frame for temporary pointers and match flags.
  No call can overwrite any saved vector header.

  Checked claims:
  * All three areas fit in one 120-byte region.
  * The linked code, guard and template input survive each call.
  * The witness vector cursors outside this region remain valid.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word}
  {base sp low guard witness : Word} {enabled empty : Bool}

/-- Code loaded away from the two calls and their operand slots. -/
def TemplateText (p : Permissions) (m : Memory) (low addr : Word)
    (image : Array (BitVec 8)) : Prop :=
  Text.Mapped addr image m ∧ TextAccess p addr image.size ∧ DisjointRead low 120 addr image.size

/-- The verifier and the two template checks share an aligned
local stack, the script object and one stack protector location. -/
structure TemplateEnv (p : Permissions) (m : Memory) (base sp low guard witness : Word)
    (r : Nat → Word) (enabled empty : Bool)
    (keep : Word → Nat → Prop := fun _ _ => True) : Prop where
  /-- The verifier prefix includes both calls and their continuations. -/
  code : TemplateText p m low base verdictCode
  /-- The P2SH call target has the expected linked bytes. -/
  p2sh : TemplateText p m low (base + 0x5504) coreRV64IsPayToScriptHash
  /-- The witness call target has the expected linked bytes. -/
  program : TemplateText p m low (base + 0x5ab2) coreRV64IsWitnessProgram
  /-- The verifier stack is 96 bytes above the lowest spill. -/
  top : sp = low + 96
  /-- The lowest spill is aligned for the two helper calls. -/
  aligned : low.toNat % 16 = 0
  /-- The verifier's own frame remains available. -/
  frame : Span p.readable sp 720 ∧ Span p.writable sp 720
  /-- Both callee frames can be read and written. -/
  localStack : Span p.readable low 96 ∧ Span p.writable low 96
  /-- Both guard loads use the same relocated pointer. -/
  cell : DataAccess p.readable (base + 0x6b6b06) 8 ∧
    DisjointRead low 120 (base + 0x6b6b06) 8 ∧ readLE m (base + 0x6b6b06) 8 = guard
  /-- The stack protector word stays outside the spill area. -/
  key : DataAccess p.readable guard 8 ∧ DisjointRead low 120 guard 8
  /-- The locking script fails both independent template tests. -/
  length : DataAccess p.readable (r 11 + 28) 4 ∧ DisjointRead low 120 (r 11 + 28) 4 ∧
    Nonmatching p m (r 11) (Slots low sp keep)
  /-- Only an active witness check can require the vector cursors. -/
  vector : enabled → DisjointRead low 120 witness 16 ∧ WitnessView p m witness empty

/-- The caller can still execute the same symbol after a framed write. -/
theorem TemplateText.after {image : Array (BitVec 8)} (text : TemplateText p m low base image)
    (change : Framed m heap low 120) : TemplateText p heap low base image :=
  ⟨change.mapped text.2.2 text.1, text.2⟩

/-- The input representation and both targets survive each of the
two helpers and the intervening verifier stores. -/
theorem TemplateEnv.after (env : TemplateEnv p m base sp low guard witness r enabled empty)
    (change : Framed m heap low 120) :
    TemplateEnv p heap base sp low guard witness r enabled empty := by
  refine ⟨env.code.after change, env.p2sh.after change, env.program.after change,
    env.top, env.aligned, env.frame, env.localStack,
    ⟨env.cell.1, env.cell.2.1, (change _ _ env.cell.2.1).trans env.cell.2.2⟩,
    env.key, ⟨env.length.1, env.length.2.1, ?_⟩, ?_⟩
  · exact env.length.2.2.after (change _ _ env.length.2.1) (fun _ _ h => h)
      (fun _ _ h i k fit => change _ _ (h.1.field i k fit))
  · intro on
    obtain ⟨away, view⟩ := env.vector on
    exact ⟨away, view.after change away⟩

/-- The caller's temporary slots are aligned for the checked loads. -/
theorem TemplateEnv.align {keep : Word → Nat → Prop}
    (env : TemplateEnv p m base sp low guard witness r enabled empty keep) :
    sp.toNat % 8 = 0 := by
  have := env.aligned
  rw [env.top, BitVec.toNat_add]
  change (low.toNat + 96) % 2 ^ 64 % 8 = 0
  omega

/-- The caller's three temporary slots are disjoint from its own code. -/
theorem TemplateEnv.safe (env : TemplateEnv p m base sp low guard witness r enabled empty) :
    DisjointRead sp 24 base verdictCode.size := by
  rw [env.top]
  exact env.code.2.2.storeField 96 24 (by decide)

/-- The verifier writes only within the top 24 bytes of the shared region. -/
theorem localFrame (top : sp = low + 96) (write : Framed m heap sp 24) :
    Framed m heap low 120 := by
  subst sp
  exact fun a n safe => write a n (safe.storeField 96 24 (by decide))

/-- A helper frame inside the shared region preserves all its outside reads. -/
theorem helperFrame {off n : Nat} (fits : off + n ≤ 120)
    (write : Framed m heap (low + BitVec.ofNat 64 off) n) : Framed m heap low 120 :=
  fun a j safe => write a j (safe.storeField off n fits)

/-- Two successive framed calls leave all other reads unchanged. -/
theorem joinFrames {n : Nat} (one : Framed m heap low n) (two : Framed heap out low n) :
    Framed m out low n :=
  fun a j safe => (two a j safe).trans (one a j safe)

/-- Neither callee can change an active slot in the verifier frame. -/
theorem callerSlot {off : Word} {n : Nat} (top : sp = low + 96) (fits : off.toNat + n ≤ 720) :
    DisjointRead low 96 (sp + off) n := by
  intro i hi
  rw [top, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm low, BitVec.add_sub_cancel,
    BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  change 96 ≤ (96 + (off.toNat + i % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
  omega

end BtcLean.Impl.ISA.RV64.Verify
