import BtcLean.Impl.ISA.X86.Pair

/-!
  # Logging overwritten pointers in the x86-64 tokenizer

  Checked claims:
  * The linked branch calls the two-word stub, reserves space,
    fills both slots and reaches the receiver store with the new
    pointer and the old pointer logged in that order.
  * The caller retains protected memory throughout the reservation
    and any mapped flush.
-/

namespace BtcLean.Impl.ISA.X86.Next.Pair

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readLE_store64 store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Barrier (Recorded selected)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 8192

/-- The pointer which the caller is about to publish. -/
def incoming (r : Nat → Word) (m : Memory) : PointerUpdate → Word
  | .directOpcode => r 7
  | .prefixOpcode => readLE m (r 4 + 72) 8
  | .directData | .prefixData => r 1
  | .failure _ => r 0

variable {respond : State → Option State} {protect live : Word → Prop}
  {machine p start limit : Word} {r u : Nat → Word} {m out : Memory}
  {kind : PointerUpdate}

/-- All caller registers used by the stores hold their staged values. -/
def Retains (expected actual : Nat → Word) : Prop :=
  ∀ i, i < 16 → i ≠ 11 → actual i = expected i

/-- The saved opcode at RSP+72 is required only at the prefixed record
update, which loads RBX after the call. -/
def SavedRecord (kind : PointerUpdate) (protect : Word → Prop) (sp : Word) : Prop :=
  kind = .prefixOpcode → Span protect (sp + 72) 8

/-- The two stores use the original new value and the old receiver
field. The reload in the prefixed case gets the original stack word. -/
theorem words (regs : Retains (staged r m kind) u) (keep : Keeps protect m out)
    (slot : SavedRecord kind protect (r 4)) :
    values u out kind = [incoming r m kind, previous r m kind] ∧
      Retains (resumeRegs (staged r m kind) m kind) (resumeRegs u out kind) := by
  have r0 := regs 0 (by decide) (by decide)
  have r1 := regs 1 (by decide) (by decide)
  have r2 := regs 2 (by decide) (by decide)
  have r6 := regs 6 (by decide) (by decide)
  have r7 := regs 7 (by decide) (by decide)
  cases kind
  case prefixOpcode =>
    have sp : u 4 = r 4 := regs 4 (by decide) (by decide)
    have old := keep.read (slot rfl)
    constructor
    · rw [values, sp, old, r2]
      rfl
    · intro i lt ne
      rw [resumeRegs, resumeRegs, put_apply, put_apply, sp, old, regs i lt ne]
      rfl
  all_goals
    refine ⟨?_, regs⟩
    simp only [values, incoming, r0, r1, r2, r6, r7]
    rfl

/-- For each enabled two-word update the linked code records the new
pointer and original field, then reaches the receiver store. -/
theorem log (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (kind : PointerUpdate)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (code : Span protect btcdAMD64NextBase btcdAMD64Next.size)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (slot : SavedRecord kind protect (r 4))
    (ready : Available false respond protect live machine p start limit m (r 4) (r 14)
      (link kind) fs) :
    ∃ t, Through step (Barrier.FlushCall respond) ⟨branch kind, r, f, m, fs⟩ t ∧
      t.pc = joinPC kind ∧ Keeps protect m t.mem ∧
      Recorded t.mem p (selected false p start limit)
        [incoming r m kind, previous r m kind] ∧
      Retains (resumeRegs (staged r m kind) m kind) t.regs ∧
      t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 := by
  obtain ⟨s, path, pc, mem, seg, rsp, args⟩ := call r f m fs kind mapped
  have thread : s.regs 14 = r 14 := by
    rw [args 14 (by decide)]
    cases kind <;> rfl
  have low : s.regs 46 = 0 := by
    rw [args 46 (by decide), ← lo]
    cases kind <;> rfl
  have high : s.regs 47 = 0 := by
    rw [args 47 (by decide), ← hi]
    cases kind <;> rfl
  have site := ready s pc mem rsp thread seg
  have run := site.run pc low high
  have push : Keeps protect m s.mem := by
    apply site.link.keeps
    rw [mem, rsp]
    exact fun _ _ apart => apart.read_store _ _
  obtain ⟨before, ⟨base, u, flags, out, fs2⟩, steps, _, last,
    ⟨backPC, fsEq, restored, ptr, zeroL, zeroH, regs, cursor, _⟩, same, _⟩ := run
  dsimp only at backPC ptr regs cursor same fsEq restored zeroL zeroH
  change base = readLE s.mem (s.regs 4) 8 at backPC
  change u 4 = s.regs 4 + 8 at restored
  have next : base = link kind := by rw [backPC, rsp, mem, readLE_store64]
  have keep : Keeps protect m out := fun a h => (same a h).trans (push a h)
  have saved : Retains (staged r m kind) u := by
    intro i lt ne
    by_cases sp : i = 4
    · subst i
      rw [restored, rsp, BitVec.sub_add_cancel]
      cases kind <;> rfl
    rw [regs i lt sp ne, put_apply]
    simp only [ne, ↓reduceIte]
    exact args i sp
  obtain ⟨data, after⟩ := words saved keep slot
  have seg' := fsEq.trans seg
  clear fsEq
  subst fs2
  clear backPC
  subst base
  have stores := fill u flags out fs kind (keep.mapped code mapped)
    (by rw [ptr]; exact site.area.slots.apart code)
  rw [ptr, data] at stores
  have trace := (Through.native path).trans (steps.tail (.inl last))
  obtain ⟨preserved, logged⟩ := site.area.fill
    (xs := [incoming r m kind, previous r m kind]) keep cursor
  refine ⟨_, trace.trans (Through.native stores), rfl, preserved, logged, after, rfl, ?_, ?_⟩
  · cases kind <;> exact zeroL
  · cases kind <;> exact zeroH

end BtcLean.Impl.ISA.X86.Next.Pair
