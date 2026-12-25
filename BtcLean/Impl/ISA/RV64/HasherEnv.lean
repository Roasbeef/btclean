import BtcLean.Impl.ISA.RV64.HasherRoutine

/-!
  # The stack block and the code of a hashing routine

  A routine writes its locals, its hash contexts and the stack below its
  frame in one block. Each write has a fixed distance from the stack
  pointer.

  Checked claims:
  * Every aligned offset in the block can be read and written.
  * No write inside the block changes linked code.
  * Aligned fields of the caller's objects can be read.
-/

namespace BtcLean.Impl.ISA.RV64.Hasher

open StackBlock (spots)
open Eval.WitnessHash (below below_eq codeAway aligned_add saved_all)

open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open CoreSha (Service)

set_option maxRecDepth 65536

variable {R : Routine} {p : Permissions} {sp a v pc : Word} {os : List (Word × Nat)}
  {m heap : Memory} {n : Nat}

/-- The mapped code, permissions and alignment for one call. -/
structure Env (R : Routine) (p : Permissions) (sp : Word) (m : Memory) : Prop where
  /-- The routine is mapped and executable. -/
  text : Mapped R.base R.code m ∧ TextAccess p R.base R.code.size
  /-- So is each service that it calls. -/
  services : ∀ k : Service, Mapped k.base k.code m ∧ TextAccess p k.base k.code.size
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : sp.toNat % 16 = 0
  /-- The whole block is readable. -/
  read : Span p.readable (sp + below.1) R.size
  /-- The whole block is writable. -/
  write : Span p.writable (sp + below.1) R.size

private theorem span {permit : Word → Prop} (h : Span permit (sp + below.1) R.size)
    (o : Word) (n : Nat) (fit : (o - below.1).toNat + n ≤ R.size) : Span permit (sp + o) n := by
  have := h.field (o - below.1).toNat n fit
  rwa [StackBlock.rebase R.zone] at this

/-- A range in the block is readable. -/
theorem Env.load (h : Env R p sp m) (o : Word) (n : Nat)
    (fit : (o - below.1).toNat + n ≤ R.size) : Span p.readable (sp + o) n := span h.read o n fit

/-- A range in the block is writable. -/
theorem Env.store (h : Env R p sp m) (o : Word) (n : Nat)
    (fit : (o - below.1).toNat + n ≤ R.size) : Span p.writable (sp + o) n := span h.write o n fit

/-- The offsets of naturally aligned accesses inside the block. -/
def Slot (R : Routine) (o : Word) (n : Nat) : Prop :=
  (o - below.1).toNat + n ≤ R.size ∧ o.toNat % n = 0 ∧ 16 % n = 0

instance instDecidableSlot (R : Routine) (o : Word) (n : Nat) : Decidable (Slot R o n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem Env.even (h : Env R p sp m) {o : Word} (slot : Slot R o n) :
    (sp + o).toNat % n = 0 := by
  have div : n ∣ 16 := Nat.dvd_of_mod_eq_zero slot.2.2
  exact aligned_add (Nat.mod_eq_zero_of_dvd (div.trans (Nat.dvd_of_mod_eq_zero h.aligned)))
    slot.2.1 (Nat.mod_eq_zero_of_dvd (div.trans (by decide)))

/-- An aligned word of the block can be loaded. -/
theorem Env.get (h : Env R p sp m) {o : Word} (slot : Slot R o n) :
    DataAccess p.readable (sp + o) n := ⟨h.even slot, h.load o n slot.1⟩

/-- The first word of the frame can be loaded. -/
theorem Env.first (h : Env R p sp m) (slot : Slot R 0 8) : DataAccess p.readable sp 8 := by
  have := h.get slot
  rwa [show sp + 0 = sp from BitVec.add_zero sp] at this

/-- The code after an aligned store in the block. -/
theorem Env.kept (h : Env R p sp m) (code : Mapped R.base R.code heap) {o : Word}
    (slot : Slot R o n) (v : Word) : Mapped R.base R.code (storeLE n heap (sp + o) v) :=
  code.afterStore n v (codeAway (h.store o n slot.1) h.text.2.2)

/-- A block that ends in an aligned store to the frame continues with
the code still mapped. -/
theorem Env.put (h : Env R p sp m) (code : Mapped R.base R.code heap) {o : Word}
    {r : Nat → Word} {post : State → Prop} (slot : Slot R o n)
    (run : Mapped R.base R.code (storeLE n heap (sp + o) v) →
      CheckedArrives p ⟨pc, r, storeLE n heap (sp + o) v⟩ post) :
    DataAccess p.writable (sp + o) n ∧
      CheckedArrives p ⟨pc, r, storeLE n heap (sp + o) v⟩ post :=
  ⟨⟨h.even slot, h.store o n slot.1⟩, run (h.kept code slot v)⟩

/-- The same for a store at the stack pointer. -/
theorem Env.putFirst (h : Env R p sp m) (code : Mapped R.base R.code heap)
    {r : Nat → Word} {post : State → Prop} (slot : Slot R 0 8)
    (run : Mapped R.base R.code (storeLE 8 heap sp v) →
      CheckedArrives p ⟨pc, r, storeLE 8 heap sp v⟩ post) :
    DataAccess p.writable sp 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 heap sp v⟩ post := by
  have := h.put (v := v) (pc := pc) (r := r) (post := post) code slot
  rw [show sp + 0 = sp from BitVec.add_zero sp] at this
  exact this run

/-- All linked code survives writes confined to writable ranges. -/
theorem Env.after {rs : List (Word × Nat)} (h : Env R p sp m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : Env R p sp heap := by
  have apart {b : Word} {k : Nat} (ex : Span p.executable b k) : Clear rs b k :=
    fun r mem => codeAway (own r mem) ex
  exact ⟨⟨keep.mapped (apart h.text.2.2) h.text.1, h.text.2⟩,
    fun k => ⟨keep.mapped (apart (h.services k).2.2) (h.services k).1, (h.services k).2⟩,
    h.aligned, h.read, h.write⟩

/-- Writes at offsets inside the block preserve all linked code. -/
theorem Env.within (h : Env R p sp m) (keep : Changes (spots sp os) m heap) (fit : Within R os) :
    Env R p sp heap := by
  refine h.after keep fun r mem => ?_
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  exact h.store o.1 o.2 (fit o inside)

/-- A checked path preserves all linked code. -/
theorem Env.trace {s t : State} (h : Env R p sp s.mem) (path : CheckedTrace p s t) :
    Env R p sp t.mem :=
  ⟨⟨path.mapped h.text.1 h.text.2.2, h.text.2⟩,
    fun k => ⟨path.mapped (h.services k).1 (h.services k).2.2, (h.services k).2⟩,
    h.aligned, h.read, h.write⟩

/-- A field of a caller object can be loaded at an offset that its size
divides. -/
theorem _root_.BtcLean.Impl.ISA.StackBlock.Foreign.load {z : Word × Nat} {o : Nat}
    (h : StackBlock.Foreign p.readable z sp (a + BitVec.ofNat 64 o) n) (even : a.toNat % 8 = 0)
    (div : (BitVec.ofNat 64 o).toNat % n = 0 ∧ 8 % n = 0) :
    DataAccess p.readable (a + BitVec.ofNat 64 o) n := by
  have small : n ∣ 8 := Nat.dvd_of_mod_eq_zero div.2
  exact ⟨aligned_add (Nat.mod_eq_zero_of_dvd (small.trans (Nat.dvd_of_mod_eq_zero even)))
    div.1 (Nat.mod_eq_zero_of_dvd (small.trans (by decide))), h.1⟩

/-- Follow consecutive stores to the frame. The first name is the
environment, the second the mapping of the current memory and the third
the access to the code. The next two are the entry and the linked bytes
of the routine. The facts rewrite registers to offsets from the stack
pointer. -/
scoped macro "rv_store " env:ident code:ident ex:ident base:ident image:ident " with "
    "[" facts:ident,* "]" : tactic =>
  `(tactic|
    repeat
      simp (config := { failIfUnchanged := false }) only [$[$facts:term],*]
      refine Env.put $env $code (by decide) ?_
      clear $code
      intro $code:ident
      replace $code : Mapped $base $image _ := $code
      rv_window $code $ex)

end BtcLean.Impl.ISA.RV64.Hasher
