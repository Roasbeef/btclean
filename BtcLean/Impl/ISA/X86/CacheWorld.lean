import BtcLean.Impl.ISA.Core.CacheImports
import BtcLean.Impl.ISA.X86.CacheConstant
import BtcLean.Impl.ISA.X86.CacheFrame
import BtcLean.Impl.ISA.X86.CacheTableCode
import BtcLean.Impl.ISA.X86.StackRoom
import BtcLean.Impl.ISA.X86.WitnessHashFrame

/-!
  # The memory that the code of the signature cache uses on x86-64

  The code reads the table, one word of the global offset table and the stack
  guard. It writes to the stack block and to the table.

  Checked claims:
  * These conditions survive writes to the stack block and to the table.
  * They hold for a call with a smaller stack block.
  * They give the stack of each function.
-/

namespace BtcLean.Impl.ISA.X86.CacheTables

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open Core (CacheImports CacheTable)
open CoreSha (Service)
open Eval.WitnessHash (codeAway)
open StackBlock (Away Nested Within spots)

/-- What the functions of the signature cache need. The stack block `z` is
measured from `sp`. -/
structure World (p : Permissions) (z : Word × Nat) (sp fs : Word) (T : CacheTable)
    (I : CacheImports) (guard : Word) (m : Memory) : Prop where
  /-- The code is mapped. -/
  linked : ∀ k : CacheTableCode, Mapped k.base k.code m ∧ UserSpan p.executable k.base k.code.size
  /-- So are the functions that copy and hash. -/
  services : ∀ k : Service, Mapped k.base k.code m ∧ UserSpan p.executable k.base k.code.size
  /-- The stack pointer has SysV alignment. -/
  aligned : sp.toNat % 16 = 0
  /-- The stack block is readable. -/
  read : UserSpan p.readable (sp + z.1) z.2
  /-- It is writable. -/
  write : UserSpan p.writable (sp + z.1) z.2
  /-- The object refers to the table. -/
  fields : T.Fields m
  /-- The parts of the table fit together. -/
  layout : T.Layout
  /-- The table can be read and written and lies outside the stack block. -/
  own : ∀ r ∈ T.regions, UserSpan p.readable r.1 r.2 ∧ UserSpan p.writable r.1 r.2 ∧
    Away z sp r.1 r.2
  /-- The stack guard. -/
  guardCell : Constant p z sp T m (fs + 40#64) guard
  /-- The global offset table has the function of the thread library. -/
  threadSlot : Constant p z sp T m coreAMD64ThreadsGOT I.threads

variable {p : Permissions} {z y : Word × Nat} {sp fs a v d : Word} {T : CacheTable}
  {I : CacheImports} {guard : Word} {m heap : Memory} {os : List (Word × Nat)}

/-- A part of the stack block. -/
theorem part {ok : Word → Prop} (h : UserSpan ok (sp + z.1) z.2) (o : Word) (n : Nat)
    (fit : (o - z.1).toNat + n ≤ z.2) : UserSpan ok (sp + o) n := by
  have := h.field (o - z.1).toNat n fit
  rwa [StackBlock.rebase z] at this

/-- The object includes the lock and the counter. -/
theorem World.object (w : World p z sp fs T I guard m) (o : Word) (n : Nat)
    (fit : (o - 208#64).toNat + n ≤ 152) :
    UserSpan p.readable (T.place + o) n ∧ UserSpan p.writable (T.place + o) n ∧
      Away z sp (T.place + o) n := by
  have h := w.own T.object (by simp)
  refine ⟨part (z := (208#64, 152)) h.1 o n fit, part (z := (208#64, 152)) h.2.1 o n fit, ?_⟩
  exact ((Apart.of_reads (a := sp + z.1) (r := T.object) h.2.2).mono_right (.offsets fit)).reads

/-- All ranges that the code changes are writable. -/
theorem World.moves (w : World p z sp fs T I guard m) :
    ∀ r ∈ T.moving, UserSpan p.writable r.1 r.2 ∧ Away z sp r.1 r.2 := by
  have object := w.object
  simp only [CacheTable.moving, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨(object _ _ (by decide)).2, (object _ _ (by decide)).2, (w.own T.slotRange (by simp)).2,
    (w.own T.markRange (by simp)).2, (w.own T.epochRange (by simp)).2⟩

/-- The code changes only writable bytes. -/
theorem World.writes (w : World p z sp fs T I guard m) (fit : Within z os) :
    ∀ r ∈ spots sp os ++ T.moving, UserSpan p.writable r.1 r.2 := by
  intro r mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
    exact part w.write o.1 o.2 (fit o inside)
  · exact (w.moves r mem).1

/-- The conditions survive writes to the stack block and to the table. -/
theorem World.after (w : World p z sp fs T I guard m)
    (keep : Changes (spots sp os ++ T.moving) m heap) (fit : Within z os) :
    World p z sp fs T I guard heap := by
  have code {b : Word} {k : Nat} (ex : UserSpan p.executable b k) :
      Clear (spots sp os ++ T.moving) b k := fun r mem => codeAway (w.writes fit r mem) ex
  exact { w with
    linked := fun k => ⟨keep.mapped (code (w.linked k).2) (w.linked k).1, (w.linked k).2⟩
    services := fun k => ⟨keep.mapped (code (w.services k).2) (w.services k).1, (w.services k).2⟩
    fields := w.fields.after w.layout keep ((w.own T.object (by simp)).2.2.clear fit)
    guardCell := w.guardCell.after keep fit
    threadSlot := w.threadSlot.after keep fit }

/-- They survive writes to the stack block. -/
theorem World.within (w : World p z sp fs T I guard m) (keep : Changes (spots sp os) m heap)
    (fit : Within z os) : World p z sp fs T I guard heap :=
  w.after (keep.mono fun _ mem => List.mem_append_left _ mem) fit

/-- They hold for a call with a stack block inside this one. -/
theorem World.nested (w : World p z sp fs T I guard m) (fit : Nested z y d)
    (even : d.toNat % 16 = 0) : World p y (sp + d) fs T I guard m := by
  have shape : sp + d + y.1 = sp + (d + y.1) := BitVec.add_assoc ..
  exact { w with
    aligned := by have := w.aligned; rw [BitVec.toNat_add]; omega
    read := by rw [shape]; exact part w.read _ _ fit
    write := by rw [shape]; exact part w.write _ _ fit
    own := fun r mem => ⟨(w.own r mem).1, (w.own r mem).2.1, (w.own r mem).2.2.nested fit⟩
    guardCell := w.guardCell.nested fit
    threadSlot := w.threadSlot.nested fit }

/-- The bottom of a block as a difference. -/
theorem bottom (sp : Word) (depth size : Nat) :
    sp + (block depth size).1 = sp - BitVec.ofNat 64 depth := (BitVec.sub_eq_add_neg ..).symm

/-- The stack of a function. -/
theorem World.room {depth size : Nat} (w : World p (block depth size) sp fs T I guard m) :
    StackRoom p depth size 8 sp := by
  refine ⟨w.aligned, bottom sp depth size ▸ w.read, ?_⟩
  have := w.write.field 0 (depth + size) (by dsimp only; omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, bottom] at this

/-- A range outside the block of a function in the form that the walk uses. -/
theorem reads {depth size n : Nat} (h : Away (block depth size) sp a n) :
    DisjointRead (sp - BitVec.ofNat 64 depth) (depth + size + 8) a n := bottom sp depth size ▸ h

/-- An entry of the table can be read and written. -/
theorem World.slot {i : Nat} (w : World p z sp fs T I guard m) (lt : i < T.size) :
    UserSpan p.readable (T.slot i) 32 ∧ UserSpan p.writable (T.slot i) 32 ∧
      Away z sp (T.slot i) 32 := by
  have own := w.own T.slotRange (by simp)
  have away := (Apart.of_reads (a := sp + z.1) (r := T.slotRange) own.2.2).mono_right
    (CacheTable.slot_part w.layout lt)
  exact ⟨own.1.field (32 * i) 32 (by dsimp only; omega),
    own.2.1.field (32 * i) 32 (by dsimp only; omega), away.reads⟩

/-- So can its mark. -/
theorem World.mark {i : Nat} (w : World p z sp fs T I guard m) (lt : i < T.size) :
    UserSpan p.readable (T.marks + word (i / 8)) 1 ∧
      UserSpan p.writable (T.marks + word (i / 8)) 1 := by
  have own := w.own T.markRange (by simp)
  exact ⟨own.1.field (i / 8) 1 (by dsimp only; omega),
    own.2.1.field (i / 8) 1 (by dsimp only; omega)⟩

/-- So can the word with the age of an entry. -/
theorem World.epoch {i : Nat} (w : World p z sp fs T I guard m) (lt : i < T.size) :
    UserSpan p.readable (T.epochs + word (8 * (i / 64))) 8 ∧
      UserSpan p.writable (T.epochs + word (8 * (i / 64))) 8 := by
  have own := w.own T.epochRange (by simp)
  exact ⟨own.1.field (8 * (i / 64)) 8 (by dsimp only; omega),
    own.2.1.field (8 * (i / 64)) 8 (by dsimp only; omega)⟩

end BtcLean.Impl.ISA.X86.CacheTables
