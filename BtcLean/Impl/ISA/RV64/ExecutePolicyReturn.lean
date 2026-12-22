import BtcLean.Impl.ISA.RV64.ExecutePolicyMasks

/-!
  # The checked flag paths in both RV64 encoding helpers

  Checked claims:
  * The common prologue is read from the called helper itself.
  * Each helper performs its own flag checks and retires its return.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {base : Word} {bytes : Array (BitVec 8)}

/-- Each encoding method starts at its own linked address and carries
its own measured body. -/
def PolicySite (base : Word) (bytes : Array (BitVec 8)) : Prop :=
  (base = btcdRV64CheckSignatureEncodingBase ∧ bytes = btcdRV64CheckSignatureEncoding) ∨
  (base = btcdRV64CheckPubKeyEncodingBase ∧ bytes = btcdRV64CheckPubKeyEncoding)

/-- Each measured method supplies the same stack check and frame setup. -/
theorem PolicySite.regions (site : PolicySite base bytes) (mapped : Mapped base bytes m)
    (ex : TextAccess p base bytes.size) (safe : DisjointRead sp 72 base bytes.size) :
    Mapped base policyGuardCode m ∧ TextAccess p base policyGuardCode.size ∧
    Mapped (base + 32) policySpillCode m ∧ TextAccess p (base + 32) policySpillCode.size ∧
    DisjointRead sp 72 (base + 32) policySpillCode.size := by
  rcases site with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [signaturePolicyCode.1, signaturePolicyCode.2]
    exact ⟨region_mapped mapped 0 8, ⟨by decide, region_span ex.2 (off := 0) (len := 8)
      (by decide)⟩, region_mapped mapped 32 14,
      ⟨by decide, region_span ex.2 (off := 32) (len := 14) (by decide)⟩,
      region_apart safe (off := 32) (len := 14) (by decide)⟩
  · rw [keyPolicyCode.1, keyPolicyCode.2]
    exact ⟨region_mapped mapped 0 8, ⟨by decide, region_span ex.2 (off := 0) (len := 8)
      (by decide)⟩, region_mapped mapped 32 14,
      ⟨by decide, region_span ex.2 (off := 32) (len := 14) (by decide)⟩,
      region_apart safe (off := 32) (len := 14) (by decide)⟩

/-- Both helpers reach their first mask with the actual receiver word
and their complete input slices after saving the link and data pointer. -/
theorem PolicySite.load {bits : Word}
    (site : PolicySite base bytes) (pc : s.pc = base)
    (mapped : Mapped base bytes s.mem) (ex : TextAccess p base bytes.size)
    (safe : DisjointRead sp 72 base bytes.size) (write : Span p.writable sp 72)
    (aligned : sp.toNat % 8 = 0) (stack : s.regs 2 = sp + 48)
    (guard : DataAccess p.readable (s.regs 27 + 16) 8)
    (room : (readLE s.mem (s.regs 27 + 16) 8).toNat < (sp + 48).toNat)
    (engine : DataAccess p.readable (s.regs 10) 4) (flags : readLE s.mem (s.regs 10) 4 = bits)
    (away : DisjointRead sp 72 (s.regs 10) 4) :
    ∃ v, CheckedTrace p s v ∧ v.pc = base + 46 ∧ v.regs 2 = sp ∧
      v.regs 27 = s.regs 27 ∧ v.regs 5 = bits ∧ v.regs 10 = s.regs 10 ∧
      v.regs 11 = s.regs 11 ∧ v.regs 12 = s.regs 12 ∧ v.regs 13 = s.regs 13 ∧
      v.mem = policySpills s.mem sp (s.regs 1) (s.regs 11) := by
  obtain ⟨first, access, second, permitted, clear⟩ := site.regions mapped ex safe
  obtain ⟨u, start, mid, top, thread, saved, vm', ptr, count, cap, same⟩ :=
    policyGuardArgs (r := s.regs) first access guard (by rw [stack]; exact room)
  obtain ⟨v, path, endAt, usp, g', value, engine', ptr', count', cap', heap⟩ :=
    policySpillWith (bits := bits) (r := u.regs) second permitted clear write aligned
      (top.trans stack)
      (by rw [vm']; exact engine) (by rw [vm']; exact flags) (by rw [vm']; exact away)
  rw [add_zero, ← pc] at start
  rw [add_zero, ← mid, ← same] at path
  rw [saved, ptr] at heap
  rw [thread] at g'
  rw [BitVec.add_assoc] at endAt
  change v.pc = base + 46 at endAt
  exact ⟨v, start.trans path, endAt, usp, g', value, engine'.trans vm', ptr'.trans ptr,
    count'.trans count, cap'.trans cap, heap⟩

/-- Both encoding methods return nil with only the saved link and the
slice pointer written, when only the relevant mask bits are clear. -/
theorem PolicySite.returnsWith {bits : Word}
    (site : PolicySite base bytes) (pc : s.pc = base)
    (mapped : Mapped base bytes s.mem) (ex : TextAccess p base bytes.size)
    (safe : DisjointRead sp 72 base bytes.size) (write : Span p.writable sp 72)
    (aligned : sp.toNat % 8 = 0) (stack : s.regs 2 = sp + 48)
    (guard : DataAccess p.readable (s.regs 27 + 16) 8)
    (room : (readLE s.mem (s.regs 27 + 16) 8).toNat < (sp + 48).toNat)
    (engine : DataAccess p.readable (s.regs 10) 4) (flags : readLE s.mem (s.regs 10) 4 = bits)
    (away : DisjointRead sp 72 (s.regs 10) 4)
    (skip : PolicySkip base bits) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (link : DataAccess p.readable sp 8) :
    Returns p s (PolicyBack (policySpills s.mem sp (s.regs 1) (s.regs 11))
      sp (s.regs 1) (s.regs 27)) := by
  obtain ⟨v, path, endAt, usp, g', value, _, _, _, _, heap⟩ :=
    site.load pc mapped ex safe write aligned stack guard room engine flags away
  have code : Mapped base bytes v.mem := by
    rw [heap]
    exact (mapped.afterStore 8 (s.regs 1) (safe.storeField 0 8 (by decide))).afterStore
      8 (s.regs 11) (safe.storeField 64 8 (by decide))
  have returnAt : readLE v.mem sp 8 = s.regs 1 := by
    rw [heap]
    rw [policySpills]
    conv_lhs => arg 2; rw [← add_zero sp]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  refine Returns.prepend path ?_
  rw [← heap, ← g']
  rcases site with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have finish := signatureMasksWith code ex value skip usp returnAt even link
    rw [← endAt] at finish
    exact finish
  · have finish := keyMasksWith code ex value skip usp returnAt even link
    rw [← endAt] at finish
    exact finish

/-- An all-zero word takes the same two nil returns. -/
theorem PolicySite.returns (site : PolicySite base bytes) (pc : s.pc = base)
    (mapped : Mapped base bytes s.mem) (ex : TextAccess p base bytes.size)
    (safe : DisjointRead sp 72 base bytes.size) (write : Span p.writable sp 72)
    (aligned : sp.toNat % 8 = 0) (stack : s.regs 2 = sp + 48)
    (guard : DataAccess p.readable (s.regs 27 + 16) 8)
    (room : (readLE s.mem (s.regs 27 + 16) 8).toNat < (sp + 48).toNat)
    (engine : DataAccess p.readable (s.regs 10) 4) (flags : readLE s.mem (s.regs 10) 4 = 0)
    (away : DisjointRead sp 72 (s.regs 10) 4) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (link : DataAccess p.readable sp 8) :
    Returns p s (PolicyBack (policySpills s.mem sp (s.regs 1) (s.regs 11))
      sp (s.regs 1) (s.regs 27)) :=
  site.returnsWith pc mapped ex safe write aligned stack guard room engine flags away
    ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩ even link

end BtcLean.Impl.ISA.RV64.Execute
