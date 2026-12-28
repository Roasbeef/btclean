import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedInput

/-!
  # The inputs of a transaction in btcd's findInputsToFetch on RV64

  Checked claims:
  * `leads_needInputs`: `findInputsToFetch` looks at the inputs of one transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {A : Activation}
  {u : Nat → Word} {n height : Nat} {p a v b z : Word} {bs : List Word} {txs : List Tx}
  {hs₀ ms : List (Word × Nat)} {depth k cap i N L : Nat} {ss : List SegwitInput}

/-- One input takes at most this much from the heap. The array gets at most `len` outpoints. -/
def needCost (G : Program) (len : Nat) : Nat := G.fee + 144 * len

/-- The registers of the loops of `findInputsToFetch`. -/
structure NeedRegs (G : Program) (x a d : Word) (len i room count : Nat) (q : Nat → Word) :
    Prop where
  /-- The stack pointer. -/
  top : q 2 = x + 18446744073709551008#64
  /-- The thread. -/
  thread : q 27 = G.thread
  /-- The room of the array. -/
  room : q 5 = BitVec.ofNat 64 room
  /-- The place of the pointer to the transaction, if there is one. -/
  place : i + 1 < len → q 6 = a + BitVec.ofNat 64 (8 * (i + 1))
  /-- The number of transactions without the coinbase. -/
  most : q 7 = BitVec.ofNat 64 (len - 1)
  /-- The number of the transaction. -/
  index : q 8 = BitVec.ofNat 64 i
  /-- The number of outpoints. -/
  count : q 9 = BitVec.ofNat 64 count
  /-- The array. -/
  data : q 10 = d

set_option maxRecDepth 65536 in
/-- The loop looks at the inputs from the number `j` on. -/
theorem leads_needInputs {post : State → Prop} (lib : CoinRuntime G V)
    (gl : CoinInputs G S) (places_ : PlaceLibrary G M) (few : txs.length < 2 ^ 31)
    (lt : i < 2 ^ 31) (deep : G.deep + 584 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551008#64, 608))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 16))
    (view : Shown G.p.readable 8 (v, 8))
    (away : Separate (needWrites (u 2)) [(v, 8), (b + 64#64, 4)])
    (ins : Pointers G S (InputAt G S) z ss) (few' : ss.length < 2 ^ 31) (most : L < 2 ^ 24)
    (rest : Nat) :
    ∀ (j : Nat) (q : Nat → Word) (heap : Memory) (hs new : List (Word × Nat)) (d y' : Word)
      (room j' : Nat) (l : List OutPoint),
      j + rest = ss.length →
    NeedState G S V M A (u 2) v b depth new (k + rest * needCost G L) p bs txs hs₀ hs ms
      [(d, 36 * room)] n t (places txs) txs.length heap →
    NeedKept u v b a height txs.length cap p heap → NeedAt G A d room l heap →
    NeedLoop (u 2) a txs.length i ss.length j' y' heap →
    l.length + rest ≤ L →
    NeedRegs G (u 2) a d txs.length i room l.length q →
    q 11 = BitVec.ofNat 64 j → q 13 = BitVec.ofNat 64 ss.length →
    q 14 = z + BitVec.ofNat 64 (8 * j) →
    (∀ q heap hs new d y' room j' x,
      x = ((ss.drop j).map (·.input.prevout)).foldl (t.need txs i) l →
      NeedState G S V M A (u 2) v b depth new k p bs txs hs₀ hs ms [(d, 36 * room)] n t
        (places txs) txs.length heap →
      NeedKept u v b a height txs.length cap p heap → NeedAt G A d room x heap →
      NeedLoop (u 2) a txs.length i ss.length j' y' heap → x.length ≤ l.length + rest →
      NeedRegs G (u 2) a d txs.length i room x.length q →
      Leads G.p G.lib ⟨0x2f8af2#64, q, heap⟩ post) →
    Leads G.p G.lib ⟨0x2f8b2e#64, q, heap⟩ post := by
  induction rest with
  | zero =>
    intro j q heap hs new d y' room j' l eq state kept list loop bound regs at11 at13 at14 done
    obtain rfl : j = ss.length := by omega
    have code := state.code.coins
    go_run
    rw [ite_eq_left le_rfl]
    refine done _ _ hs new d y' room j' l ?_ ?_ kept list loop (Nat.le_refl _) regs
    · simp
    · simpa using state
  | succ rest ih =>
    intro j q heap hs new d y' room j' l eq state kept list loop bound regs at11 at13 at14 done
    have lt' : j < ss.length := by omega
    obtain ⟨shown, own, input⟩ := ins.at_ lt'
    have code := state.code.coins
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    rw [Nat.succ_mul, ← Nat.add_assoc] at state
    refine leads_needInput lib gl places_ few lt deep frame args view away state kept list loop
      shown own input (by omega) (by unfold needCost; omega)
      regs.top regs.thread regs.room regs.count regs.data at11 at14
      fun q heap hs d room new state kept list loop top thread data count room' => ?_
    have step : (z + BitVec.ofNat 64 (8 * j)) + 8#64 = z + BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
    have step' : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := (BitVec.ofNat_add ..).symm
    have code := state.code.coins
    have grown := t.need_length txs i l ss[j].input.prevout
    have fold : ((ss.drop j).map (·.input.prevout)).foldl (t.need txs i) l =
        ((ss.drop (j + 1)).map (·.input.prevout)).foldl (t.need txs i)
          (t.need txs i l ss[j].input.prevout) := by
      rw [List.drop_eq_getElem_cons lt', List.map_cons, List.foldl_cons]
    rw [fold] at done
    have kept' := kept
    have loop' := loop
    obtain ⟨-, -, -, list', count', -, -, -⟩ := kept
    obtain ⟨most, index, place, inputs, number, cell⟩ := loop
    generalize t.need txs i l ss[j].input.prevout = x at *
    generalize z + BitVec.ofNat 64 (8 * j) = c at *
    go_run 0x166
    refine ih (j + 1) _ heap hs new d c room j x (by omega) state kept' list loop' (by omega)
      ?_ ?_ ?_ ?_
      fun q heap hs new d y' room j' x' eq' state kept list loop le regs => done q heap hs new d y'
        room j' x' eq' state kept list loop (by omega) regs
    · constructor <;> try first | assumption | simp only [↓readPut]
      exact fun _ => trivial
    · simp only [↓readPut, step']
    · simp only [↓readPut]
    · simp only [↓readPut, step]

end BtcLean.Impl.ISA.RV64.Chain
