import BtcLean.Impl.ISA.X86.SeparatorBlocks
import BtcLean.Impl.ISA.X86.SeparatorGiven
import BtcLean.Impl.ISA.X86.SeparatorState

/-!
  # The loop of removeOpcodeRaw on x86-64

  Until the first separator the loop has no buffer, and its output is a prefix
  of the script. The first separator allocates a buffer as large as the script.

  Checked claims:
  * One pass reads one opcode and keeps the invariant of the Script rule.
  * The buffer always has room for the next opcode.
-/

namespace BtcLean.Impl.ISA.X86.Separators

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.TokenizerImages

/-- The output slice of the loop. The flag tells if the loop dropped a
separator. -/
def Output (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (first : Memory)
    (size : Nat) (out : List UInt8) (buf len room : Word) (cost : Nat) (m : Memory) :
    Bool → Prop
  | false => buf = 0 ∧ cost = 0
  | true => len = word out.length ∧ room = word size ∧ cost = H.charge size ∧
      GoOwned p H a I buf size m ∧ (∀ i, i < size → ¬H.live first (buf + word i)) ∧
      Stored buf out m

/-- The state at the head of the loop. -/
structure Head (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (link src : Word) (code : List UInt8) (cap pos : Nat)
    (out : List UInt8) (changed : Bool) (s : State) : Prop where
  /-- Execution is at the head. -/
  run : Runs (here + 168) sp g s
  /-- The registers hold the output slice, and the frame holds the arguments. -/
  slice : ∃ buf len room cost, Loads sp buf len room pos s.regs ∧
    Kept p H layout sp g depth I start first
      (tokens 80 src code.length cap pos ++ args link src code.length cap) cost s.mem ∧
    Output p H ⟨sp, depth, layout.top⟩ I first code.length out buf len room cost s.mem changed
  /-- The output so far agrees with the Script rule. -/
  plan : Spend.Stripping code pos out changed

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link src buf len room : Word}
  {depth cap pos size cost more : Nat} {I : Word → Prop} {start first m heap : Memory}
  {code out : List UInt8} {changed : Bool} {s : State} {l : Fields} {post : State → Prop}

/-- The output slice survives a block that does not write to it. -/
theorem Output.carry
    (h : Output p H ⟨sp, depth, layout.top⟩ I first size out buf len room cost m changed)
    (k : Kept p H layout sp g depth I start m l more heap) (fits : out.length ≤ size) :
    Output p H ⟨sp, depth, layout.top⟩ I first size out buf len room cost heap changed := by
  cases changed with
  | false => exact h
  | true =>
    obtain ⟨len, room, cost, own, free, stored⟩ := h
    exact ⟨len, room, cost, own.after k.effect.grown, free, fun i hi =>
      (k.same (.owned own) i (by omega)).trans (stored i hi)⟩

/-- The addresses in the code of the routine are canonical. -/
private theorem canonical {k : Nat} (small : k ≤ 792) : (here + word k).toNat < 2 ^ 47 := by
  have base : here.toNat = 0x796320 := by decide
  rw [BitVec.toNat_add, base, word, BitVec.toNat_ofNat]
  omega

/-- One pass of the loop reads one opcode. -/
theorem Head.pass (head : Head p H sp g depth I start first link src code cap pos out changed s)
    (needs : Needs p lib H depth I start)
    (given : Given p H ⟨sp, depth, layout.top⟩ first src code cap) (lt : pos < code.length)
    (next : ∀ t pos' out' changed', pos < pos' →
      Head p H sp g depth I start first link src code cap pos' out' changed' t →
      Served p lib post t) : Served p lib post s := by
  obtain ⟨buf, len, room, cost, loads, kept, output⟩ := head.slice
  have plan := head.plan
  have deep := needs.deep
  have bound := given.bound
  obtain ⟨tok, rest, parsed, _⟩ := plan.parses.read lt
  have moved := Spend.tokenCursor lt parsed
  have small := plan.room
  refine .block (invoke kept.rebase needs.code needs.user (by omega) head.run loads (by omega))
    fun t ⟨q, k1, at_, tokAt⟩ => ?_
  have k2 := kept.join k1
  refine .block (k1.read needs.user at_ needs.next needs.tables deep (canonical (k := 198)
    (by decide)) tokAt (by decide) (of_decide_eq_true rfl) (k2.source given.source)
    (fun i hi => (k2.same given.source i hi).trans (given.stored i hi)) bound
    ⟨given.fits, given.limit⟩ lt parsed) fun u ⟨run, yes, k3⟩ => ?_
  have k4 : Kept p H layout sp g depth I start first (known link src code.length cap buf len room
      pos (pos + tok.byteSize) tok.opcode) cost u.mem := by simpa using kept.join k3
  have entry := ((needs.tables.now k4.frame).1.2 tok.opcode).1
  have output := output.carry k3 (by omega)
  refine .block (tested k4 needs.code needs.user run yes
    (needs.tables.lookup needs.user given.source.1 tok.opcode).2 entry) fun v ⟨run, mem⟩ => ?_
  rw [← mem] at k4 output
  -- A block that ends at the head of the loop without a store.
  have again {out' : List UInt8} {changed' : Bool} {buf' len' room' : Word} {cost' : Nat}
      {w x : State} (k : Kept p H layout sp g depth I start first (known link src code.length cap
        buf' len' room' pos (pos + tok.byteSize) tok.opcode) cost' w.mem)
      (o : Output p H ⟨sp, depth, layout.top⟩ I first code.length out' buf' len' room' cost' w.mem
        changed') (d : Spend.Stripping code (pos + tok.byteSize) out' changed')
      (run : Runs (here + 168) sp g x)
      (loads : Loads sp buf' len' room' (pos + tok.byteSize) x.regs)
      (same : x.mem = w.mem) : Served p lib post x := by
    rw [← same] at k o
    go_forget k (tokens 80 src code.length cap (pos + tok.byteSize) ++
      args link src code.length cap)
    exact next x _ _ _ (by omega) ⟨run, ⟨buf', len', room', cost', loads, k, o⟩, d⟩
  have inside : pos + tok.byteSize ≤ code.length := by omega
  by_cases sep : tok.opcode = 171
  · rw [ite_eq_left sep] at run
    have plan' := plan.skip lt parsed sep
    cases changed with
    | true =>
      have some := (New.of_owned output.2.2.2.1 output.2.2.2.2.1).ne_nil (by omega)
      exact .block (Separators.again k4 needs.code needs.user run some (by omega))
        fun w ⟨run, loads, mem⟩ => again k4 output plan' run loads mem
    | false =>
      obtain ⟨rfl, rfl⟩ := output
      obtain rfl := plan.same rfl
      obtain ⟨d, low, slices⟩ := needs.slices
      refine .block (reserve k4 needs.code needs.user (by omega) run)
        fun w ⟨at_, type, lenAt, capAt⟩ => ?_
      refine k4.slice (k := .byte) slices at_ needs.make low (canonical (k := 280) (by decide))
        needs.type type lenAt capAt (Nat.zero_le _) (by omega)
        (by simpa [GoElement.width] using given.room) (of_decide_eq_true rfl) (by decide)
        fun x run k5 own fresh => ?_
      simp only [GoElement.width, Nat.one_mul, Nat.zero_add] at k5 own fresh
      refine .block (fill k5.rebase needs.code needs.user (by omega) run (by omega)
        ⟨by omega, given.fits, given.limit⟩) fun y ⟨q, k6, at_, dst, srcAt, count⟩ => ?_
      have k7 := k5.join k6
      have size : (code.take pos).length = pos := by rw [List.length_take]; omega
      have bytes : Stored src code q := fun i hi =>
        (k7.same given.source i hi).trans (given.stored i hi)
      refine k7.append needs.copies at_ needs.move (by omega) (canonical (k := 389) (by decide))
        (out := []) (chunk := code.take pos) (own.after k6.effect.grown) fresh.free
        (fun i hi => absurd hi (Nat.not_lt_zero i)) (dst.trans (BitVec.add_zero _).symm) srcAt
        (by rw [count, size]) (by rw [size, List.length_nil]; omega) (by omega)
        (by simpa [size, word] using (k7.source given.source).part 0 pos (by omega))
        (by simpa [Spend.scriptChunk, word] using bytes.interval (cut := 0) plan.inside)
        fun z run k8 own stored => ?_
      refine .block (filled k8 needs.code needs.user run (by omega))
        fun a ⟨run, loads, mem⟩ => ?_
      exact again (changed' := true) k8
        ⟨by rw [List.nil_append, size], rfl, by omega, own, fresh.free, stored⟩ plan'
        run loads mem
  rw [ite_eq_right sep] at run
  have plan' := plan.keep lt parsed sep
  cases changed with
  | true =>
    obtain ⟨rfl, rfl, rfl, own, free, stored⟩ := output
    have some := (New.of_owned own free).ne_nil (by omega)
    have size := Spend.scriptChunk_length (cut := pos) inside
    refine .block (append k4.rebase needs.code needs.user (by omega) run some (by omega)
      ⟨by omega, inside, given.fits, given.limit⟩ (by omega))
      fun w ⟨q, k5, at_, dst, srcAt, count⟩ => ?_
    have k6 := k4.join k5
    have bytes : Stored src code q := fun i hi =>
      (k6.same given.source i hi).trans (given.stored i hi)
    refine k6.append needs.copies at_ needs.move (by omega) (canonical (k := 613) (by decide))
      (chunk := Spend.scriptChunk code pos (pos + tok.byteSize)) (own.after k5.effect.grown) free
      (fun i hi => (k5.same (.owned own) i (by omega)).trans (stored i hi)) dst srcAt
      (by rw [count, size]) (by rw [size]; omega) (by omega)
      (by rw [size]; exact (k6.source given.source).part pos _ (by omega)) (bytes.interval inside)
      fun z run k7 own stored => ?_
    refine .block (appended k7 needs.code needs.user run (by omega))
      fun a ⟨run, loads, mem⟩ => ?_
    exact again (changed' := true) k7
      ⟨by rw [List.length_append, size], rfl, by omega, own, free, stored⟩ plan' run loads mem
  | false =>
    obtain ⟨rfl, rfl⟩ := output
    exact .block (idle k4 needs.code needs.user run (by omega))
      fun w ⟨run, loads, mem⟩ => again (changed' := false) k4 ⟨rfl, rfl⟩ plan' run loads mem

end BtcLean.Impl.ISA.X86.Separators
