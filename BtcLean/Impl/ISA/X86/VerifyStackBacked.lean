import BtcLean.Impl.ISA.X86.VerifyStackSlots

/-!
  # Releasing an x86-64 stack with null slots

  The destructor visits each slot in push order. A null pointer
  advances the cursor directly. Every other slot leads to one
  sized delete before the same cursor increment.

  Checked claims:
  * Exactly the nonempty payloads are deleted, in push order.
  * The array is deleted once and the verifier returns its saved verdict.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {base sp canary ret array slot ptr stop : Word}
  {ok : Bool} {capacity : Nat} {live : Word → Prop} {response : State → Option State}
  {s t : State} {items rest : Items} {bytes : List UInt8}

private theorem Request.before {link dest size : Word} {call : State}
    (h : Request p base sp link dest size t call)
    (trace : CheckedTrace p s t) (fs : t.fsBase = s.fsBase) (mem : t.mem = s.mem) :
    Request p base sp link dest size s call :=
  ⟨trace.trans h.1, by rw [← fs, ← mem]; exact h.2.1, h.2.2⟩

private theorem StackReleases.beyond
    (h : StackReleases p live response base sp array capacity items s)
    (trace : CheckedTrace p s t) (fs : t.fsBase = s.fsBase) (mem : t.mem = s.mem) :
    StackReleases p live response base sp array capacity items t := by
  match items, h with
  | [], h =>
    rw [StackReleases] at h ⊢
    exact fun free call req => h free call (req.before trace fs mem)
  | (_, _) :: _, h =>
    rw [StackReleases] at h ⊢
    refine ⟨fun free call req => h.1 free call (req.before trace fs mem), ?_⟩
    rintro u ⟨call, req, reply⟩ pc
    exact h.2 u ⟨call, req.before trace fs mem, reply⟩ pc

private theorem StackDeleted.before {back : State}
    (h : StackDeleted p live response base sp array capacity items t back)
    (trace : CheckedTrace p s t) (fs : t.fsBase = s.fsBase) (mem : t.mem = s.mem) :
    StackDeleted p live response base sp array capacity items s back := by
  match items, h with
  | [], h =>
    rw [StackDeleted] at h ⊢
    obtain ⟨call, req, reply⟩ := h
    exact ⟨call, req.before trace fs mem, reply⟩
  | (_, _) :: _, h =>
    rw [StackDeleted] at h ⊢
    obtain ⟨u, ⟨call, req, reply⟩, rest⟩ := h
    exact ⟨u, ⟨call, req.before trace fs mem, reply⟩, rest⟩

/-- All nonempty items and the array have been released before
the saved verdict reaches the original caller. -/
def StackFinished (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp ret array : Word) (r : Nat → Word) (ok : Bool) (capacity : Nat)
    (items : Items) (s : State) : Prop :=
  ∃ back, StackDeleted p live response base sp array capacity (buffers items) s back ∧
    Returns p back (fun t => t.pc = ret ∧ t.fsBase = s.fsBase ∧ GetOp.Restored r t.regs ∧
      t.regs 0 = answer ok ∧ Retained live sp s.mem t.mem)

/-- The cursor increment is reached with these slots unvisited. -/
private def Advances (p : Permissions) (live : Word → Prop)
    (response : State → Option State) (base sp canary ret array stop : Word) (r : Nat → Word)
    (ok : Bool) (capacity : Nat) (items : Items) : Prop :=
  ∀ s slot, Cleanup p live base sp s.fsBase canary ret r s.mem → s.pc = base + 798 →
    Leaving sp array stop ok s.regs → s.regs 14 = slot →
    stop = slot + 24 + word (24 * items.length) →
    Remaining p (withRegion live array (24 * capacity)) sp s.mem (slot + 24) items →
    readLE s.mem (sp + 2000#64) 8 = array + word (24 * capacity) →
    StackReleases p live response base sp array capacity (buffers items) s →
    StackFinished p live response base sp ret array r ok capacity items s

private theorem visit
    (rest_done : Advances p live response base sp canary ret array stop r ok capacity rest)
    (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (arrive : CheckedArrives p s fun t =>
      t.pc = (if ptr = 0 then base + 798 else base + 776) ∧ t.fsBase = s.fsBase ∧
      t.mem = s.mem ∧ Leaving sp array stop ok t.regs ∧ t.regs 14 = slot ∧ t.regs 7 = ptr)
    (last : stop = slot + 24 + word (24 * rest.length))
    (todo : Remaining p (withRegion live array (24 * capacity)) sp s.mem slot
      ((ptr, bytes) :: rest))
    (limit : readLE s.mem (sp + 2000#64) 8 = array + word (24 * capacity))
    (runtime : StackReleases p live response base sp array capacity
      (buffers ((ptr, bytes) :: rest)) s) :
    StackFinished p live response base sp ret array r ok capacity ((ptr, bytes) :: rest) s := by
  by_cases none : bytes = []
  · subst none
    have zero := todo.backed.null ptr (by simp)
    obtain ⟨_, t, path, pc, fs, mem, state, cur, _⟩ := arrive
    rw [ite_eq_left zero] at pc
    have current : Cleanup p live base sp t.fsBase canary ret r t.mem := by
      rw [fs, mem]
      exact env
    obtain ⟨back, deleted, before, out, run, decode, step, link, tls, done⟩ :=
      rest_done t slot current pc state cur last
        (mem.symm ▸ todo.after fun _ _ _ _ => rfl) (mem.symm ▸ limit)
        (StackReleases.beyond runtime path fs mem)
    exact ⟨back, StackDeleted.before deleted path fs mem, before, out, run, decode, step,
      link, tls.trans fs, mem ▸ done⟩
  have pos := List.length_pos_iff.mpr none
  have fresh := todo.backed.head pos
  have shape : buffers ((ptr, bytes) :: rest) = (ptr, bytes) :: buffers rest := by
    simp [buffers, none]
  rw [StackFinished, shape]
  rw [shape, StackReleases] at runtime
  have nz : ptr ≠ 0 := fresh.1.1
  simp only [ite_eq_right nz] at arrive
  have outside : Span (fun x => ¬withItems (withRegion live array (24 * capacity))
      (buffers rest) x) ptr bytes.length := by
    rw [withItems_buffers]
    exact fresh.1.2.2
  obtain ⟨t, via, pc, thread, state, cur, next, kept⟩ :=
    releaseAt (protect := withItems (withRegion live array (24 * capacity)) (buffers rest))
      env (fun _ hx => .inl (.inl hx))
      (by simpa using todo.read.field 0 24 (by rw [List.length_cons]; omega))
      (todo.slots.2.1 none) nz arrive (runtime.1 outside)
  have capacityAt : readLE t.mem (sp + 2000#64) 8 = array + word (24 * capacity) := by
    have old : Retained live sp s.mem t.mem :=
      fun a k span gap => kept a k (span.mono fun _ hx => .inl (.inl hx)) gap
    exact (old.slot env.frame 2000#64 (by decide) (by decide)).trans limit
  obtain ⟨back, deleted, before, out, run, decode, step, link, tls, regs, value, same⟩ :=
    rest_done t slot next pc state cur last
      (todo.after (by rw [← withItems_buffers]; exact kept)) capacityAt
      (runtime.2 t via pc)
  refine ⟨back, ?_, before, out, run, decode, step, link, tls.trans thread, regs, value, ?_⟩
  · rw [StackDeleted]
    exact ⟨t, via, deleted⟩
  exact fun a k span gap => (same a k span gap).trans
    (kept a k (span.mono fun _ hx => .inl (.inl hx)) gap)

private theorem sizeCons (n : Nat) : word (24 * (n + 1)) = 24 + word (24 * n) := by
  rw [word, word, Nat.mul_succ, Nat.add_comm (24 * n) 24, BitVec.ofNat_add,
    show (24 : Word) = BitVec.ofNat 64 24 from rfl]

private theorem advanced (a : Word) {n : Nat} (pos : 0 < n) (fit : n < 2 ^ 64) :
    a ≠ a + word n := by
  intro same
  have value := congrArg BitVec.toNat (congrArg (· - a) same)
  simp only [BitVec.sub_self, BitVec.add_comm a, BitVec.add_sub_cancel, word,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at value
  omega

private theorem advances (slots : DataAllocation live p array (24 * capacity)) (items : Items) :
    Advances p live response base sp canary ret array stop r ok capacity items := by
  induction items with
  | nil =>
    intro s slot env pc state cur last _ limit runtime
    exact finishStackArray env pc (by simpa [last, word] using state) cur limit slots runtime
  | cons item rest ih =>
    obtain ⟨ptr, bytes⟩ := item
    intro s slot env pc state cur last todo limit runtime
    have more : slot + 24 ≠ stop := by
      rw [last]
      exact advanced _ (by simp) (lt_of_le_of_lt (Nat.le_add_left _ _) todo.fits)
    have step := env.advanceSlot pc state cur more
      (by simpa using todo.read.field 0 8 (by rw [List.length_cons]; omega)) todo.slots.1
    refine visit ih env step ?_ todo limit runtime
    rw [last, List.length_cons, sizeCons, ← BitVec.add_assoc]

/-- From the destructor's entry, every nonempty item and the common array
are deleted before the caller's RET delivers the selected verdict. -/
theorem finishBacked (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (pc : s.pc = base + 750)
    (state : Leaving sp array (array + word (24 * items.length)) ok s.regs)
    (occupied : items ≠ [])
    (todo : Remaining p (withRegion live array (24 * capacity)) sp s.mem array items)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + word (24 * capacity))
    (slots : DataAllocation live p array (24 * capacity))
    (runtime : StackReleases p live response base sp array capacity (buffers items) s) :
    StackFinished p live response base sp ret array r ok capacity items s := by
  match items, occupied with
  | (ptr, bytes) :: rest, _ =>
    obtain ⟨loc, regs, flags, heap, tls⟩ := s
    dsimp only at pc state env todo limit
    subst loc
    have fit := todo.fits
    have more : array ≠ array + word (24 * ((ptr, bytes) :: rest).length) :=
       advanced _ (by simp) (lt_of_le_of_lt (Nat.le_add_left _ _) fit)
    have first := destroyFirst (f := flags) (fs := tls) env.code.1 state more
      (by simpa using todo.read.field 0 24 (by rw [List.length_cons]; omega))
      todo.slots.1 env.code.2.1
    refine visit (advances slots rest) env first ?_ todo limit runtime
    rw [List.length_cons, sizeCons, ← BitVec.add_assoc]

end BtcLean.Impl.ISA.X86.Verify
