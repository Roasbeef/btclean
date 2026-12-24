import BtcLean.Impl.ISA.X86.VerifyStackSaved
import BtcLean.Impl.ISA.X86.VerifySavedPairFirst
import BtcLean.Impl.ISA.X86.VerifySavedPairSecond
import BtcLean.Impl.ISA.X86.VerifySavedPairArray
import BtcLean.Impl.ISA.X86.VerifySavedPairReleaseFrame

/-!
  # Releasing a saved stack of any legal size on x86-64

  With P2SH enabled the verifier holds a copy of the unlocked stack. After
  its verdict it releases every copied payload in order and then the array.

  Checked claims:
  * Each payload is released once, with its own size.
  * The array is released last, and the verdict and the main bounds survive.
  * Only the verifier's own spills are written.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (savedFrom savedFrom_length cell_succ)
open KeyHash.Backup (ReleaseFrame)
open VerifyWitness (resume resume_abi)
open StackItems (Items Contents)

variable {flags : Script.Flags} {s t : State} {array bound : Word} {yes : Bool} {items : Items}
  {m : Memory}

/-- The payloads are released in order at the destructor's one call site. -/
def PayloadsDeleted : Items → State → State → Prop
  | [], s, t => t = s
  | (ptr, bytes) :: rest, s, t => ∃ a,
      ViaDelete permissions live respond coreAMD64VerifyScriptBase sp 692 ptr
        (word bytes.length) s a ∧ PayloadsDeleted rest a t

/-- The saved payloads and then their array are released. The verifier then
goes on to its main stack. -/
def SavedDeleted (items : Items) (s t : State) : Prop :=
  ∃ a back, PayloadsDeleted (savedFrom 0 items) s a ∧
    ViaDelete permissions live respond coreAMD64VerifyScriptBase sp 725 backup
      (word (24 * items.length)) a back ∧ CheckedTrace permissions back t

/-- The state after the release of the item at this index. -/
structure SavedAt (flags : Script.Flags) (array bound : Word) (yes : Bool) (count i : Nat)
    (s : State) : Prop where
  /-- The verifier's frame is intact. -/
  frame : ReleaseFrame flags array bound yes s
  /-- The return enters the loop directly. -/
  pc : s.pc = coreAMD64VerifyScriptBase + 692
  /-- The start of the array is retained. -/
  start : s.regs 14 = backup
  /-- The cursor is at the item just released. -/
  slot : s.regs 15 = cell i
  /-- The size spill holds the size of the array. -/
  size : readLE s.mem (sp + 1952#64) 8 = word (24 * count)
  /-- The end pointer follows all saved items. -/
  stop : readLE s.mem (sp + 1960#64) 8 = cell count

/-- Different indices have different addresses. -/
theorem cell_ne {i n : Nat} (less : i < n) (limit : n ≤ 1000) : cell i ≠ cell n := by
  intro eq
  have := congrArg BitVec.toNat eq
  rw [cell_toNat (by omega), cell_toNat limit] at this
  omega

/-- The spills lie below every saved item. -/
theorem cellRead {i : Nat} (legal : i < 1000) {heap : Memory} (keep : Framed m heap sp 1968)
    (off : Nat) (fit : off + 8 ≤ 24) :
    readLE heap (cell i + word off) 8 = readLE m (cell i + word off) 8 := by
  have place := cell_toNat legal.le
  have gap : DisjointRead sp 1968 (cell i) 24 := separate (by decide) (by omega)
    (.inl (le_trans (by decide : sp.toNat + 1968 ≤ 0x4300000) (by omega)))
  exact keep _ _ (gap.field off 8 fit)

/-- The header of one saved item, through any run of releases. -/
theorem cellHeader {i : Nat} (legal : i < 1000) {heap : Memory} (keep : Framed m heap sp 1968)
    {ptr : Word} {bytes : List UInt8}
    (item : Output.Holds m (cell i) ptr (ptr + word bytes.length) bytes) :
    readLE heap (cell i) 8 = ptr ∧ readLE heap (cell i + 16) 8 = ptr + word bytes.length := by
  constructor
  · have := cellRead legal keep 0 (by decide)
    rw [show cell i + word 0 = cell i from BitVec.add_zero _] at this
    exact this.trans item.1.1
  exact (cellRead legal keep 16 (by decide)).trans item.1.2.2

/-- Every saved item is readable. -/
theorem cellReadable {i : Nat} (legal : i < 1000) : UserSpan permissions.readable (cell i) 24 :=
  readable (by rw [cell_toNat legal.le]; omega)

/-- The array is nonnull. -/
theorem backup_ne : (backup : Word) ≠ 0 := by decide

/-- One release after another reaches the last saved item. -/
theorem SavedAt.rest {count : Nat} (limit : count ≤ 1000) (rest : Items) : ∀ {i s},
    SavedAt flags array bound yes count i s → i + 1 + rest.length = count →
    Contents m (cell (i + 1)) rest → (∀ item ∈ rest, item.1 ≠ 0) → Framed m s.mem sp 1968 →
    ∃ t, PayloadsDeleted rest s t ∧ SavedAt flags array bound yes count (count - 1) t ∧
      Framed m t.mem sp 1968 := by
  induction rest with
  | nil =>
    intro i s h total _ _ keep
    rw [List.length_nil] at total
    exact ⟨s, rfl, by rwa [show count - 1 = i by omega], keep⟩
  | cons item rest ih =>
    obtain ⟨ptr, bytes⟩ := item
    intro i s h total entries nonzero keep
    rw [List.length_cons] at total
    have env := h.frame.env
    have nz : ptr ≠ 0 := nonzero _ List.mem_cons_self
    obtain ⟨first, cap⟩ := cellHeader (by omega) keep entries.head
    have run := dropSavedSecond (f := s.flags) (fs := s.fsBase) env.code.1
      env.access env.write h.frame.bounds h.start h.slot
      (by rw [cell_succ]; exact cell_ne (by omega) limit) h.stop h.size
      (by rw [cell_succ]; exact cellReadable (by omega))
      (by rw [cell_succ]; exact first) nz (by rw [cell_succ]; exact cap)
      env.target env.code.2.1
    rw [← h.pc] at run
    obtain ⟨_, call, edge, args, bp, first, last, no, base, pos, width, stop⟩ := run
    obtain ⟨via, pc, fresh, more⟩ := h.frame.release edge args nz bp first last no
    have regs := (resume_abi live call 0).2.2.2.1
    have next : SavedAt flags array bound yes count (i + 1) (resume call 0) :=
      ⟨fresh, pc, (regs 14 (by decide)).trans base,
        ((regs 15 (by decide)).trans pos).trans (cell_succ i), width, stop⟩
    obtain ⟨t, tail, done, kept⟩ := ih next (by omega)
      (by rw [← cell_succ]; exact entries.tail)
      (fun item h => nonzero item (List.mem_cons_of_mem _ h))
      (fun a k gap => (more a k gap).trans (keep a k gap))
    exact ⟨t, ⟨_, via, tail⟩, done, kept⟩

/-- The destructor releases the whole copy and continues at the main stack. -/
theorem releaseSaved (entries : Contents s.mem backup (savedFrom 0 items))
    (nonzero : ∀ item ∈ savedFrom 0 items, item.1 ≠ 0) (nonempty : items ≠ [])
    (limit : items.length ≤ 1000) (frame : ReleaseFrame flags array bound yes s)
    (pc : s.pc = coreAMD64VerifyScriptBase + 645) (start : s.regs 14 = backup)
    (stop : readLE s.mem (sp + 1928#64) 8 = cell items.length)
    (size : readLE s.mem (sp + 1952#64) 8 = word (24 * items.length)) :
    ∃ t, SavedDeleted items s t ∧ t.pc = coreAMD64VerifyScriptBase + 750 ∧
      ReleaseFrame flags array bound yes t ∧ Framed s.mem t.mem sp 1968 := by
  obtain ⟨⟨old, bytes⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  have count : ((old, bytes) :: rest).length = rest.length + 1 := List.length_cons
  have zero : cell 0 = backup := BitVec.add_zero _
  have nz : area 0 ≠ 0 := nonzero _ List.mem_cons_self
  rw [← zero] at entries start
  obtain ⟨first, cap⟩ := cellHeader (by decide) (fun _ _ _ => rfl) entries.head
  have run := dropSavedFirst (f := s.flags) (fs := s.fsBase) frame.env.code.1
    frame.env.access frame.env.write frame.bounds start (cell_ne (by omega) limit) stop size
    (cellReadable (by decide)) (separate (by decide) (by decide) (by decide)) first nz cap
    frame.env.target frame.env.code.2.1
  rw [← pc] at run
  obtain ⟨_, call, edge, args, bp, first, last, no, base, pos, width, limit'⟩ := run
  obtain ⟨one, pc, fresh, keep⟩ := frame.release edge args nz bp first last no
  have regs := (resume_abi live call 0).2.2.2.1
  have next : SavedAt flags array bound yes ((old, bytes) :: rest).length 0 (resume call 0) :=
    ⟨fresh, pc, ((regs 14 (by decide)).trans base).trans zero, (regs 15 (by decide)).trans pos,
      width, limit'⟩
  obtain ⟨u, tail, done, kept⟩ := next.rest limit (savedFrom 1 rest)
    (by rw [savedFrom_length]; omega)
    (by rw [← cell_succ]; exact entries.tail)
    (fun item h => nonzero item (List.mem_cons_of_mem _ h)) keep
  have env := done.frame.env
  have run := dropSavedArray (f := u.flags) (fs := u.fsBase) env.code.1
    env.access env.write done.frame.bounds done.start done.slot backup_ne done.size
    (done.stop.trans (by rw [cell_succ]; rfl)) env.target env.code.2.1
  rw [← done.pc] at run
  obtain ⟨_, call, edge, args, bp, first, last, no⟩ := run
  obtain ⟨freed, pc, fresh, last⟩ := done.frame.release edge args backup_ne bp first last no
  have jump := afterSavedHeader (f := (resume call 0).flags) (r := (resume call 0).regs)
    (fs := (resume call 0).fsBase) fresh.env.code.1 fresh.env.code.2.1
  rw [← pc] at jump
  obtain ⟨_, t, path, entry, tls, regs, same⟩ := jump
  refine ⟨t, ⟨u, _, ⟨_, one, tail⟩, freed, path⟩, entry, ⟨same.symm ▸ fresh.env,
    tls.trans fresh.tls, regs.symm ▸ fresh.bounds⟩, ?_⟩
  rw [same]
  exact fun a k gap => (last a k gap).trans (kept a k gap)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
