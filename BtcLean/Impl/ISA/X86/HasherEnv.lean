import BtcLean.Impl.ISA.X86.HasherRoutine
import BtcLean.Impl.ISA.X86.VectorFrame

/-!
  # The stack block and the code of an x86-64 hashing routine

  A routine writes its locals, its hash contexts and the stack below its
  frame in one block. Each write has a fixed distance from the stack
  pointer.

  Checked claims:
  * Every offset range in the block can be read and written.
  * No write inside the block changes linked code.
-/

namespace BtcLean.Impl.ISA.X86.Hasher

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Service)
open Eval.WitnessHash (below codeAway link_eq)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {R : Routine} {p : Permissions} {sp v w pc fs : Word} {f : Flags}
  {os : List (Word × Nat)} {m heap : Memory} {n : Nat} {r : Nat → Word} {post : State → Prop}

/-- The mapped code, permissions and alignment for one call. -/
structure Env (R : Routine) (p : Permissions) (sp : Word) (m : Memory) : Prop where
  /-- The routine is mapped and executable. -/
  text : Mapped R.base R.code m ∧ UserSpan p.executable R.base R.code.size
  /-- So is each service that it calls. -/
  services : ∀ k : Service, Mapped k.base k.code m ∧ UserSpan p.executable k.base k.code.size
  /-- The stack pointer has SysV alignment. -/
  aligned : sp.toNat % 16 = 0
  /-- The whole block is readable. -/
  read : UserSpan p.readable (sp + below.1) R.size
  /-- The whole block is writable. -/
  write : UserSpan p.writable (sp + below.1) R.size

private theorem span {permit : Word → Prop} (h : UserSpan permit (sp + below.1) R.size)
    (o : Word) (n : Nat) (fit : (o - below.1).toNat + n ≤ R.size) :
    UserSpan permit (sp + o) n := by
  have := h.field (o - below.1).toNat n fit
  rwa [StackBlock.rebase R.zone] at this

/-- A range in the block is readable. -/
theorem Env.load (h : Env R p sp m) (o : Word) (n : Nat)
    (fit : (o - below.1).toNat + n ≤ R.size) : UserSpan p.readable (sp + o) n :=
  span h.read o n fit

/-- A range in the block is writable. -/
theorem Env.store (h : Env R p sp m) (o : Word) (n : Nat)
    (fit : (o - below.1).toNat + n ≤ R.size) : UserSpan p.writable (sp + o) n :=
  span h.write o n fit

/-- The slot for a pushed link is writable. -/
theorem Env.push (h : Env R p sp m) : UserSpan p.writable (sp - 8) 8 := by
  have fit : (18446744073709551608#64 - below.1).toNat + 8 ≤ R.size := R.room
  exact link_eq sp ▸ h.store 18446744073709551608#64 8 fit

/-- A vector slot stays aligned at each multiple of sixteen. -/
theorem Env.vector (h : Env R p sp m) (o : Word) (even : o.toNat % 16 = 0) :
    (sp + o).toNat % 16 = 0 := by
  have := h.aligned
  rw [BitVec.toNat_add]
  omega

/-- The code after a store in the block. -/
theorem Env.kept (h : Env R p sp m) (code : Mapped R.base R.code heap) {o : Word}
    (fit : (o - below.1).toNat + n ≤ R.size) (v : Word) :
    Mapped R.base R.code (storeLE n heap (sp + o) v) :=
  code.afterStore n v (codeAway (h.store o n fit) h.text.2)

/-- A block that ends in a store to the frame continues with the code
still mapped. -/
theorem Env.put (h : Env R p sp m) (code : Mapped R.base R.code heap) {o : Word}
    (fit : (o - below.1).toNat + n ≤ R.size)
    (run : Mapped R.base R.code (storeLE n heap (sp + o) v) →
      CheckedArrives p ⟨pc, r, f, storeLE n heap (sp + o) v, fs⟩ post) :
    UserSpan p.writable (sp + o) n ∧
      CheckedArrives p ⟨pc, r, f, storeLE n heap (sp + o) v, fs⟩ post :=
  ⟨h.store o n fit, run (h.kept code fit v)⟩

/-- The same for an aligned vector store. -/
theorem Env.put16 (h : Env R p sp m) (code : Mapped R.base R.code heap) {o q : Word}
    (fit : (o - below.1).toNat + 16 ≤ R.size ∧ o.toNat % 16 = 0 ∧ q = o + 8 ∧
      (o - below.1).toNat + 8 ≤ R.size ∧ (q - below.1).toNat + 8 ≤ R.size)
    (run : Mapped R.base R.code (storeLE 8 (storeLE 8 heap (sp + o) v) (sp + q) w) →
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 heap (sp + o) v) (sp + q) w, fs⟩ post) :
    UserSpan p.writable (sp + o) 16 ∧ (sp + o).toNat % 16 = 0 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 heap (sp + o) v) (sp + q) w, fs⟩ post :=
  ⟨h.store o 16 fit.1, h.vector o fit.2.1,
    run (h.kept (h.kept code fit.2.2.2.1 v) fit.2.2.2.2 w)⟩

/-- All linked code survives writes confined to writable ranges. -/
theorem Env.after {rs : List (Word × Nat)} (h : Env R p sp m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) : Env R p sp heap := by
  have apart {b : Word} {k : Nat} (ex : UserSpan p.executable b k) : Clear rs b k :=
    fun r mem => codeAway (own r mem) ex
  exact ⟨⟨keep.mapped (apart h.text.2) h.text.1, h.text.2⟩,
    fun k => ⟨keep.mapped (apart (h.services k).2) (h.services k).1, (h.services k).2⟩,
    h.aligned, h.read, h.write⟩

/-- Writes at offsets inside the block preserve all linked code. -/
theorem Env.within (h : Env R p sp m) (keep : Changes (spots sp os) m heap) (fit : Within R os) :
    Env R p sp heap := by
  refine h.after keep fun r mem => ?_
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  exact h.store o.1 o.2 (fit o inside)

/-- A checked path preserves all linked code. -/
theorem Env.trace {s t : State} (h : Env R p sp s.mem) (path : CheckedTrace p s t) :
    Env R p sp t.mem := by
  have keep {b : Word} {code : Array (BitVec 8)} (image : Mapped b code s.mem)
      (ex : UserSpan p.executable b code.size) : Mapped b code t.mem :=
    fun i lt => (path.frame (p.protectedCode _ (ex.2 i lt).2)).trans (image i lt)
  exact ⟨⟨keep h.text.1 h.text.2, h.text.2⟩,
    fun k => ⟨keep (h.services k).1 (h.services k).2, (h.services k).2⟩,
    h.aligned, h.read, h.write⟩

/-- A push moves the stack pointer to a smaller offset. -/
theorem shift (a b : Word) : sp + a - b = sp + (a - b) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

/-- Follow consecutive stores to the frame. The first name is the
environment and the second the mapping of the current memory. The next
two are the entry and the linked bytes of the routine. The facts rewrite
registers to offsets from the stack pointer. -/
scoped macro "x86_store " env:ident code:ident base:ident image:ident " with "
    "[" facts:ident,* "]" : tactic =>
  `(tactic|
    repeat
      simp (config := { failIfUnchanged := false }) only [$[$facts:term],*,
        VectorFrame.zeroAdd, VectorFrame.addZero, BitVec.add_assoc, BitVec.reduceAdd,
        shift, BitVec.reduceSub]
      first
        | refine Env.put $env $code (by decide) ?_
        | refine Env.put16 $env $code (by decide) ?_
      clear $code
      intro $code:ident
      replace $code : Mapped $base $image _ := $code
      x86_block $code)

end BtcLean.Impl.ISA.X86.Hasher
