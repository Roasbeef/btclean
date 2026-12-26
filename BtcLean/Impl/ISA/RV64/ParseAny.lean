import BtcLean.Impl.ISA.RV64.ParseWrong

/-!
  # A call to checkScriptParses for any script on RV64

  btcd checks that a script parses before it runs the script. Both results use
  the unused stack, and only a malformed script takes memory from the heap.

  Checked claims:
  * Every run returns. The error is nil if and only if the script parses.
  * Apart from the heap, a run changes only the unused stack and the first
    bytes of the argument space.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Handler (Ground)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {m start : Memory} {t : State}
  {G : Ground} {lib : Library} {a : StackArea} {post : State → Prop}
  {r : Nat → Word} {data cap link g : Word} {bytes : List UInt8} {fee : Nat}

/-- The parser changes only its own stack and the first argument slots. -/
theorem Accepted.spent (h : Accepted p H a g I link m t) (f : GoFrame p H a g I start m)
    (slots : 32 ≤ a.top) : GoSpent H a.sp [(a.sp + word 8, 16)] 0 m t.mem := by
  refine ⟨h.grown, fun x safe out => ?_⟩
  have low := f.held.deep
  have whole := (f.held.base f.held.read).1
  have place := x.isLt
  have bound := a.sp.isLt
  have args := out _ (.head _)
  dsimp only at args
  rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat] at args
  by_cases inner : a.sp.toNat ≤ x.toNat ∧ x.toNat < a.sp.toNat + a.top
  · have byte (off : Nat) (choice : off = 0 ∨ 24 ≤ off) (fits : off + 8 ≤ a.top)
        (at_ : a.sp.toNat + off ≤ x.toNat) (close : x.toNat < a.sp.toNat + off + 8) :
        t.mem x = m x := by
      have same := word_bytes (h.slot off choice fits) (x.toNat - (a.sp.toNat + off)) (by omega)
      rwa [show a.sp + word off + word (x.toNat - (a.sp.toNat + off)) = x from
        BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_add, BitVec.toNat_add, word, word, BitVec.toNat_ofNat,
            BitVec.toNat_ofNat]
          omega)] at same
    by_cases first : x.toNat < a.sp.toNat + 8
    · exact byte 0 (.inl rfl) (by omega) (by omega) (by omega)
    · by_cases last : x.toNat < a.sp.toNat + a.top - 8
      · exact byte (x.toNat - a.sp.toNat) (.inr (by omega)) (by omega) (by omega) (by omega)
      exact byte (a.top - 8) (.inr (by omega)) (by omega) (by omega) (by omega)
  · refine h.outer x ?_
    change a.depth + a.top ≤ _
    rw [BitVec.toNat_sub, StackArea.below_nat (by omega)]
    rcases safe.high with under | over <;> omega

/-- Every run of checkScriptParses returns nil if and only if the script
parses. -/
theorem parsesRun (code : ParseCode G lib) (f : GoFrame G.p G.H a G.g G.I G.start G.start)
    (deep : 328 ≤ a.depth) (slots : 296 ≤ a.top) (tables : Tables G.p G.I data bytes G.start)
    (ret : r 1 = link) (even : link &&& ~~~1 = link) (stack : r 2 = a.sp) (thread : r 27 = G.g)
    (version : r 10 = 0) (arg : r 11 = data) (len : r 12 = word bytes.length) (more : r 13 = cap)
    (script : Span G.I data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), G.start (data + word i) = bytes[i].toBitVec)
    (size : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap.toNat) (small : cap.toNat < 2 ^ 63)
    (pay : ∀ n ≤ 128, G.H.charge n + G.H.charge 24 ≤ fee) (rich : fee ≤ G.H.room G.start)
    (k : ∀ t : State, t.pc = link → t.regs 2 = a.sp → t.regs 27 = G.g →
      (t.regs 10 = 0 ↔ Spend.Parses bytes) →
      GoSpent G.H a.sp [(a.sp + word 8, 16)] fee G.start t.mem → Served G.p lib post t) :
    Served G.p lib post ⟨btcdRV64CheckScriptParsesBase, r, G.start⟩ := by
  by_cases valid : Spend.Parses bytes
  · refine .block (parseRun f deep slots code.parser code.next tables code.barrier ret even stack
      thread version arg len more script contents size fits small valid) fun t h => ?_
    exact k t h.pc h.stack h.thread ⟨fun _ => valid, fun _ => h.nil⟩
      ((h.spent f (by omega)).weaken (Nat.zero_le _))
  exact wrongRun code f deep slots tables ret even stack thread version arg len more script
    contents size fits small valid pay rich fun t pc sp g err spent =>
      k t pc sp g ⟨fun nil => absurd nil err, fun parses => absurd parses valid⟩ spent

end BtcLean.Impl.ISA.RV64.ScriptHash
