import BtcLean.Impl.ISA.RV64.CacheConstant
import BtcLean.Impl.ISA.RV64.CacheLock
import BtcLean.Impl.ISA.RV64.CacheTableCode
import BtcLean.Impl.ISA.RV64.HasherEnv

/-!
  # The memory that the code of the signature cache uses on RV64

  The code reads the table, the global offset table and the stack guard. It
  writes to the stack block and to the table.

  Checked claims:
  * These conditions survive writes to the stack block and to the table.
  * They hold for a call with a smaller stack block.
  * They give the environment of each function.
-/

namespace BtcLean.Impl.ISA.RV64.CacheTables

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core (CacheImports CacheTable)
open CoreSha (Service)
open Eval.WitnessHash (codeAway aligned_add)
open Hasher (Env Routine)
open StackBlock (Away Foreign Nested Within spots)

/-- What the functions of the signature cache need. The stack block `z` is
measured from `sp`. -/
structure World (p : Permissions) (z : Word × Nat) (sp : Word) (T : CacheTable) (I : CacheImports)
    (cell guard : Word) (m : Memory) : Prop where
  /-- The code is mapped. -/
  linked : ∀ k : CacheTableCode, Mapped k.base k.code m ∧ TextAccess p k.base k.code.size
  /-- So are the functions that copy and hash. -/
  services : ∀ k : Service, Mapped k.base k.code m ∧ TextAccess p k.base k.code.size
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : sp.toNat % 16 = 0
  /-- The stack block is readable. -/
  read : Span p.readable (sp + z.1) z.2
  /-- It is writable. -/
  write : Span p.writable (sp + z.1) z.2
  /-- The object refers to the table. -/
  fields : T.Fields m
  /-- The parts of the table fit together. -/
  layout : T.Layout
  /-- The table can be read and written and lies outside the stack block. -/
  own : ∀ r ∈ T.regions, Span p.readable r.1 r.2 ∧ Span p.writable r.1 r.2 ∧ Away z sp r.1 r.2
  /-- The global offset table refers to the stack guard. -/
  guardSlot : Constant p z sp T m 0xd04a98 cell
  /-- The stack guard. -/
  guardCell : Constant p z sp T m cell guard
  /-- It is aligned. -/
  round : cell.toNat % 8 = 0
  /-- The global offset table has the addresses of the lock functions. -/
  readSlot : Constant p z sp T m coreRV64ReadLockGOT I.read
  /-- The second one. -/
  writeSlot : Constant p z sp T m coreRV64WriteLockGOT I.write
  /-- The third one. -/
  unlockSlot : Constant p z sp T m coreRV64UnlockGOT I.unlock
  /-- The function of the thread library. -/
  threadSlot : Constant p z sp T m coreRV64ThreadsGOT I.threads
  /-- The lock functions have instruction addresses. -/
  even : I.read &&& ~~~1 = I.read ∧ I.write &&& ~~~1 = I.write ∧ I.unlock &&& ~~~1 = I.unlock

variable {p : Permissions} {z y : Word × Nat} {sp a v d : Word} {T : CacheTable}
  {I : CacheImports} {cell guard : Word} {m heap : Memory} {os : List (Word × Nat)}

/-- A part of the stack block. -/
theorem part {ok : Word → Prop} (h : Span ok (sp + z.1) z.2) (o : Word) (n : Nat)
    (fit : (o - z.1).toNat + n ≤ z.2) : Span ok (sp + o) n := by
  have := h.field (o - z.1).toNat n fit
  rwa [StackBlock.rebase z] at this

/-- The object includes the lock and the counter. -/
theorem World.object (w : World p z sp T I cell guard m) (o : Word) (n : Nat)
    (fit : (o - 208#64).toNat + n ≤ 152) :
    Span p.readable (T.place + o) n ∧ Span p.writable (T.place + o) n ∧
      Away z sp (T.place + o) n := by
  have h := w.own T.object (by simp)
  refine ⟨part (z := (208#64, 152)) h.1 o n fit, part (z := (208#64, 152)) h.2.1 o n fit, ?_⟩
  exact ((Apart.of_reads (a := sp + z.1) (r := T.object) h.2.2).mono_right (.offsets fit)).reads

/-- All ranges that the code changes are writable. -/
theorem World.moves (w : World p z sp T I cell guard m) :
    ∀ r ∈ T.moving, Span p.writable r.1 r.2 ∧ Away z sp r.1 r.2 := by
  have object := w.object
  simp only [CacheTable.moving, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨(object _ _ (by decide)).2, (object _ _ (by decide)).2, (w.own T.slotRange (by simp)).2,
    (w.own T.markRange (by simp)).2, (w.own T.epochRange (by simp)).2⟩

/-- The code changes only writable bytes. -/
theorem World.writes (w : World p z sp T I cell guard m) (fit : Within z os) :
    ∀ r ∈ spots sp os ++ T.moving, Span p.writable r.1 r.2 := by
  intro r mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
    exact part w.write o.1 o.2 (fit o inside)
  · exact (w.moves r mem).1

/-- The conditions survive writes to the stack block and to the table. -/
theorem World.after (w : World p z sp T I cell guard m)
    (keep : Changes (spots sp os ++ T.moving) m heap) (fit : Within z os) :
    World p z sp T I cell guard heap := by
  have code {b : Word} {k : Nat} (ex : Span p.executable b k) :
      Clear (spots sp os ++ T.moving) b k := fun r mem => codeAway (w.writes fit r mem) ex
  exact { w with
    linked := fun k => ⟨keep.mapped (code (w.linked k).2.2) (w.linked k).1, (w.linked k).2⟩
    services := fun k => ⟨keep.mapped (code (w.services k).2.2) (w.services k).1, (w.services k).2⟩
    fields := w.fields.after w.layout keep ((w.own T.object (by simp)).2.2.clear fit)
    guardSlot := w.guardSlot.after keep fit
    guardCell := w.guardCell.after keep fit
    readSlot := w.readSlot.after keep fit
    writeSlot := w.writeSlot.after keep fit
    unlockSlot := w.unlockSlot.after keep fit
    threadSlot := w.threadSlot.after keep fit }

/-- They survive writes to the stack block. -/
theorem World.within (w : World p z sp T I cell guard m) (keep : Changes (spots sp os) m heap)
    (fit : Within z os) : World p z sp T I cell guard heap :=
  w.after (keep.mono fun _ mem => List.mem_append_left _ mem) fit

/-- They hold for a call with a stack block inside this one. -/
theorem World.nested (w : World p z sp T I cell guard m) (fit : Nested z y d)
    (even : d.toNat % 16 = 0) : World p y (sp + d) T I cell guard m := by
  have shape : sp + d + y.1 = sp + (d + y.1) := BitVec.add_assoc ..
  exact { w with
    aligned := by have := w.aligned; rw [BitVec.toNat_add]; omega
    read := by rw [shape]; exact part w.read _ _ fit
    write := by rw [shape]; exact part w.write _ _ fit
    own := fun r mem => ⟨(w.own r mem).1, (w.own r mem).2.1, (w.own r mem).2.2.nested fit⟩
    guardSlot := w.guardSlot.nested fit
    guardCell := w.guardCell.nested fit
    readSlot := w.readSlot.nested fit
    writeSlot := w.writeSlot.nested fit
    unlockSlot := w.unlockSlot.nested fit
    threadSlot := w.threadSlot.nested fit }

/-- The environment of a function with its frame at offset `d`. -/
theorem World.env {Q : Routine} (w : World p z sp T I cell guard m)
    (text : Mapped Q.base Q.code m ∧ TextAccess p Q.base Q.code.size)
    (fit : Nested z Q.zone d) (even : d.toNat % 16 = 0) : Env Q p (sp + d) m := by
  have v := w.nested fit even
  exact ⟨text, v.services, v.aligned, v.read, v.write⟩

/-- An aligned field of the object can be read. -/
theorem World.load (w : World p z sp T I cell guard m) (o : Word) (n : Nat)
    (fit : (o - 208#64).toNat + n ≤ 152) (even : o.toNat % n = 0 ∧ 8 % n = 0) :
    DataAccess p.readable (T.place + o) n :=
  ⟨aligned_add (Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero even.2).trans
      (Nat.dvd_of_mod_eq_zero w.layout.even))) even.1
    (Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero even.2).trans (by decide))),
    (w.object o n fit).1⟩

/-- It can be written. -/
theorem World.store (w : World p z sp T I cell guard m) (o : Word) (n : Nat)
    (fit : (o - 208#64).toNat + n ≤ 152) (even : o.toNat % n = 0 ∧ 8 % n = 0) :
    DataAccess p.writable (T.place + o) n :=
  ⟨(w.load o n fit even).1, (w.object o n fit).2.1⟩

/-- An entry of the table can be read and written. -/
theorem World.slot {i : Nat} (w : World p z sp T I cell guard m) (lt : i < T.size) :
    Span p.readable (T.slot i) 32 ∧ Span p.writable (T.slot i) 32 ∧ Away z sp (T.slot i) 32 := by
  have own := w.own T.slotRange (by simp)
  have away := (Apart.of_reads (a := sp + z.1) (r := T.slotRange) own.2.2).mono_right
    (CacheTable.slot_part w.layout lt)
  exact ⟨own.1.field (32 * i) 32 (by dsimp only; omega),
    own.2.1.field (32 * i) 32 (by dsimp only; omega), away.reads⟩

/-- So can its mark. -/
theorem World.mark {i : Nat} (w : World p z sp T I cell guard m) (lt : i < T.size) :
    DataAccess p.readable (T.marks + word (i / 8)) 1 ∧
      DataAccess p.writable (T.marks + word (i / 8)) 1 := by
  have own := w.own T.markRange (by simp)
  exact ⟨⟨Nat.mod_one _, own.1.field (i / 8) 1 (by dsimp only; omega)⟩,
    ⟨Nat.mod_one _, own.2.1.field (i / 8) 1 (by dsimp only; omega)⟩⟩

/-- So can the word with the age of an entry. -/
theorem World.epoch {i : Nat} (w : World p z sp T I cell guard m) (lt : i < T.size) :
    DataAccess p.readable (T.epochs + word (8 * (i / 64))) 8 ∧
      DataAccess p.writable (T.epochs + word (8 * (i / 64))) 8 := by
  have own := w.own T.epochRange (by simp)
  have small := w.layout.small
  have even : (T.epochs + word (8 * (i / 64))).toNat % 8 = 0 := by
    have := w.layout.round
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  exact ⟨⟨even, own.1.field (8 * (i / 64)) 8 (by dsimp only; omega)⟩,
    ⟨even, own.2.1.field (8 * (i / 64)) 8 (by dsimp only; omega)⟩⟩

end BtcLean.Impl.ISA.RV64.CacheTables
