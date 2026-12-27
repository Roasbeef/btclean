import BtcLean.Impl.ISA.HashStack
import BtcLean.Impl.ISA.X86.DigestCode
import BtcLean.Impl.ISA.X86.LoopLeaf
import BtcLean.Impl.ISA.X86.StackCall
import BtcLean.Impl.ISA.X86.StackEntry
import BtcLean.Impl.ISA.X86.StackOutcome

/-!
  # The hash opcodes of btcd on x86-64

  A hash opcode replaces the top item of the main stack with its digest. The
  proof here is for any function with the shape that the five functions share.

  Checked claims:
  * On an empty stack the function returns an error.
  * Otherwise the digest replaces the top item, and the function returns nil.
-/

namespace BtcLean.Impl.ISA.X86.Digest

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Handler (hashStack)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop

/-- What a hash opcode needs besides its own code. The allocator uses `d` bytes
of stack, and the hash function uses `depth` bytes. -/
structure DigestNeeds (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) (type callee : Word × Array (BitVec 8)) (wide depth fee : Nat)
    (hash : List UInt8 → List UInt8) : Prop where
  /-- The removal of the top item. -/
  stack : StackNeeds p lib H d I start
  /-- The allocator. -/
  object : Linked p I start (btcdAMD64NewObjectBase, btcdAMD64NewObject)
  /-- It allocates an array of the type. -/
  make : ArrayRoutine p lib H type wide d
  /-- The descriptor of the type. -/
  type : Constant p I start type
  /-- The hash function returns the digest. -/
  run : HashRoutine p lib H I start callee wide depth fee hash
  /-- The code of the hash function. -/
  code : Linked p I start callee
  /-- The word of the write barrier is zero. -/
  quiet : Quiet p I start

variable {lib : Library} {base : Word} {type callee : Word × Array (BitVec 8)}
  {img : Array (BitVec 8)} {f wide popped made hashed copied d depth fee : Nat}
  {hash : List UInt8 → List UInt8}

/-- A hash opcode does what its rule on the main stack says. -/
theorem digest_run {j : Job} {op : UInt8}
    (code : ∀ I m, Linked j.p I m (base, img) → Canonical j.p →
      DigestCode j.p j.H I m base type.1 callee.1 f wide popped made hashed copied)
    (frame : f = 104 ∨ f = 144 ∨ f = 168)
    (known : ∀ v m, Given j v m → Linked j.p v.I m (base, img) ∧
      DigestNeeds j.p lib j.H d v.I m type callee wide depth fee hash)
    (size : ∀ bytes, (hash bytes).length = wide) (short : wide ≤ 520)
    (cost : j.H.charge wide + fee ≤ j.fee) (box : j.H.charge 24 ≤ j.fee)
    (deep : f + 216 ≤ j.need ∧ f + 152 + d ≤ j.need ∧ f + 8 + depth ≤ j.need) :
    StackRuns j lib base opcodeArgs op fun _ => hashStack hash := by
  rintro v s rfl e
  obtain ⟨text, needs⟩ := known v s.mem e.given
  have user := e.user
  have ready := code _ _ text user
  obtain ⟨items, o⟩ := e.opened (n := 40) text (by decide)
  have g := e.given.stage
  have canonical := o.enter.canonical
  have room := o.room
  have small : f ≤ 168 := by omega
  obtain ⟨sp, at_, run, b, close⟩ := StackStage.place (L := ⟨f, 40⟩) (d := j.need - f)
    o.enter (by dsimp only; omega) (by dsimp only; omega) o.owned o.holds
  have some8 : 8 ≤ j.need - f := by omega
  have engine : UserSpan j.p.readable j.pl.vm 1 := user.read (by
    have := g.read.field 0 1 (by decide)
    rwa [BitVec.add_zero] at this)
  have start := e.run.stack
  -- What the function leaves is what the loop expects.
  have ends {t : State} {l : Fields} {cost : Nat}
      (run : Runs (readLE s.mem (s.regs 4) 8) (sp + word (f + 8)) (s.regs 14) t)
      (stage : Stage j.p j.H ⟨f, 40⟩ (ranges (j.pl.vm + 288) j.pl.main j.pl.rows) sp (s.regs 14)
        (j.need - f) v.I s.mem s.mem l cost t.mem) (le : cost ≤ j.fee)
      (out : StackOutcome j.p j.H (j.pl.vm + 288) j.pl.main j.pl.rows items s.mem t.mem (t.regs 0)
        (hashStack hash v.st.stack)) :
      Back s t ∧ StackAfter j v s.mem (hashStack hash v.st.stack) (t.regs 0) t.mem := by
    have ⟨back, effect⟩ := close stage run
    refine ⟨back, out.after e.given o.stack (n := 40) (by decide) le ?_⟩
    rw [← start]
    exact effect.spent
  refine .block (ready.opens b.stage.kept some8 run e.args.2.2.2.2 engine)
    fun u ⟨m, k, at1, u0, u3⟩ => ?_
  refine (b.turn k).nip (i := 0) at1 needs.stack (by omega) ready.canonical.1 u0
    (by rw [u3]; rfl) (by omega)
    (by rcases frame with rfl | rfl | rfl <;> exact of_decide_eq_true rfl) (by dsimp only; omega)
    (fun t x rest eq run item b2 => ?_) fun t eq run fault b2 => ?_
  · obtain rfl : items = x :: rest := by
      cases items with
      | nil => simp [StackMoves.nip] at eq
      | cons y ys => simpa [StackMoves.nip] using eq
    have few := o.few
    have limit : j.pl.rows < 2 ^ 31 := e.given.holds.engine.short
    rw [List.length_cons] at few
    have seen := o.stack.2.2.2 x (.head _)
    have ⟨_, _, few', fits, legal⟩ := seen
    have left := b2.stage.effect.grown.room
    -- The array.
    refine .block (ready.save b2.stage.kept some8 run item) fun u ⟨m, k, at2, u0⟩ => ?_
    refine k.array needs.make at2 needs.object (by omega) ready.canonical.2.1 needs.type u0
      (by omega) (by rcases frame with rfl | rfl | rfl <;> exact of_decide_eq_true rfl)
      (by dsimp only; omega) fun w run k own fresh => ?_
    have left := k.effect.grown.room
    -- The digest.
    refine .block (ready.ask k.rebase some8 run rfl) fun u ⟨m, k3, at3, u0, u3, u1⟩ => ?_
    have still := (b2.turn (k.join k3)).stage.kept.frame
    refine k3.digest needs.run at3 needs.code (by omega) ready.canonical.2.2 u0 u3 u1
      ⟨?_, ?_⟩ seen.2.2.1 (.input still (seen.1.mono fun _ h => h.1) (seen.1.mono fun _ h => h.2))
      (fun i hi => ?_) (by omega)
      (by rcases frame with rfl | rfl | rfl <;> exact of_decide_eq_true rfl)
      (by dsimp only; omega) fun t run k4 found => ?_
    · rw [word, BitVec.toNat_ofNat]
      omega
    · rw [word, BitVec.toNat_ofNat]
      omega
    · rw [still.same _ (seen.1.2 i hi).2]
      exact seen.2.1 i hi
    -- The push.
    refine .block (ready.copy (k.join k4) run found (own.after k4.effect.grown) fresh.free)
      fun u ⟨run, k5, found, own, u1⟩ => ?_
    have b3 := b2.turn k5
    let y : Item := ⟨w.regs 0, wide, hash x.bytes⟩
    refine .block (ready.push (x := y) b3.rebase (size _) rfl needs.quiet canonical run u1
      (by omega)) fun z ⟨run, z0, c⟩ => .done ?_
    have total := b3.stage.join c.stage
    refine ends run total (by omega) ?_
    rw [o.bytes]
    refine ⟨z0, y, rest, rfl, ?_, c.holds, fun y mem => .tail _ mem⟩
    refine ((NewItem.buffer (L := ⟨f, 40⟩) own fresh.free (fun i hi => ?_) ?_ (size _).le
      (by omega)).before b2.stage.effect.grown).after b c.stage.effect
    · rw [found i (size _ ▸ hi), List.getD_eq_getElem _ _ hi]
    · rw [size]
      exact short
  have none : items = [] := by
    cases items with
    | nil => rfl
    | cons y ys => simp [StackMoves.nip] at eq
  subst none
  refine .block (ready.bad b2.stage.kept (.tail _ (.head _)) canonical run fault.ne_nil)
    fun u ⟨run, same, err⟩ => .done ?_
  refine ends run (same ▸ b2.stage) (by omega) ?_
  rw [o.bytes]
  exact err

end BtcLean.Impl.ISA.X86.Digest
