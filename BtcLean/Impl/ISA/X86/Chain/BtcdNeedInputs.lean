import BtcLean.Impl.ISA.X86.Chain.BtcdNeedInput

/-!
  # The inputs of a transaction in btcd's findInputsToFetch on x86-64

  Checked claims:
  * `leads_needInputs`: `findInputsToFetch` looks at the inputs of one transaction.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinMapView Given InputAt PlaceView Pointers)
open BtcLean.Impl.ISA.RV64.Chain (NeedAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {u : Nat → Word}
  {n cost cost' D : Nat} {p a v b z : Word} {bs : List Word} {txs : List Tx}
  {hs₀ ms ws : List (Word × Nat)} {depth k cap i L : Nat} {start : Memory}
  {ss : List SegwitInput} {fs : Word}

/-- One input takes at most this much from the heap. The array gets at most `len` outpoints. -/
def needCost (G : Program) (len : Nat) : Nat := G.fee + 144 * len

/-- The registers of the loops of `findInputsToFetch`. -/
structure NeedRegs (a d : Word) (len i room count : Nat) (q : Nat → Word) : Prop where
  /-- The number of the transaction. -/
  index : q 1 = BitVec.ofNat 64 i
  /-- The number of transactions without the coinbase. -/
  most : q 7 = BitVec.ofNat 64 (len - 1)
  /-- The pointers to them, if there are any. -/
  place : 1 < len → q 6 = a + 8#64
  /-- The array. -/
  data : q 0 = d
  /-- The room of the array. -/
  room : q 2 = BitVec.ofNat 64 room
  /-- The number of outpoints. -/
  count : q 3 = BitVec.ofNat 64 count

set_option maxRecDepth 65536 in
/-- The loop looks at the inputs from the number `j` on. -/
theorem leads_needInputs {post : State → Prop} (lib : CoinRuntime G V)
    (gl : CoinInputs G S) (places_ : PlaceLibrary G M) (few : txs.length < 2 ^ 31)
    (lt : i < 2 ^ 31) (deep : G.deep + 632 ≤ depth)
    (ready : Ready G S u start [(u 4 + 8#64, 16)] [(v, 8), (b + 64#64, 4)] D cost) (big : 608 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 16)) (view : Shown (reads G.p) 8 (v, 8))
    (ins : Pointers G.base S (InputAt G.base S) z ss) (few' : ss.length < 2 ^ 31)
    (most : L < 2 ^ 24) (rest : Nat) :
    ∀ (j : Nat) (q : Nat → Word) (g : Flags) (heap : Memory) (hs new : List (Word × Nat)) (d : Word)
      (room n j' : Nat) (t : CoinTable) (l : List OutPoint),
      j + rest = ss.length →
    NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new (k + rest * needCost G L) p bs
      txs hs₀ hs ms [(d, 36 * room)] n t (places txs) txs.length heap →
    Midway G 600 u start q heap → NeedKept u v b a txs.length cap p heap →
    NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l heap →
    NeedLoop (u 4) a z txs.length i ss.length j' heap → l.length + rest ≤ L →
    NeedRegs a d txs.length i room l.length q → q 8 = BitVec.ofNat 64 ss.length → q 9 = z →
    q 10 = BitVec.ofNat 64 j →
    (∀ q g heap hs new d room j' x,
      x = ((ss.drop j).map (·.input.prevout)).foldl (t.need txs i) l →
      NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new k p bs txs hs₀ hs ms
        [(d, 36 * room)] n t (places txs) txs.length heap →
      Midway G 600 u start q heap → NeedKept u v b a txs.length cap p heap →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d room x heap →
      NeedLoop (u 4) a z txs.length i ss.length j' heap → x.length ≤ l.length + rest →
      NeedRegs a d txs.length i room x.length q →
      Leads G.p G.lib ⟨0x7c81cb#64, q, g, heap, fs⟩ post) →
    Leads G.p G.lib ⟨0x7c8239#64, q, g, heap, fs⟩ post := by
  induction rest with
  | zero =>
    intro j q g heap hs new d room n j' t l eq state mid kept list loop bound regs at8 at9 at10
      done
    obtain rfl : j = ss.length := by omega
    have code := state.code.coins
    xgo_run
    rw [ite_eq_left le_rfl]
    refine done _ _ _ hs new d room j' l ?_ ?_ mid kept list loop (Nat.le_refl _) regs
    · simp
    · simpa using state
  | succ rest ih =>
    intro j q g heap hs new d room n j' t l eq state mid kept list loop bound regs at8 at9 at10
      done
    have lt' : j < ss.length := by omega
    obtain ⟨shown, own, input⟩ := ins.at_ lt'
    have code := state.code.coins
    xgo_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    rw [Nat.succ_mul, ← Nat.add_assoc] at state
    refine leads_needInput lib gl places_ few lt deep ready big args view mid state kept list loop
      shown own input (by omega) (by unfold needCost; omega) regs.room regs.data regs.count at9
      at10 fun q g heap hs d room new state mid kept list loop at0 at3 at1 => ?_
    have code := state.code.coins
    have grown := CoinTable.need_length t txs i l ss[j].input.prevout
    have fold : ((ss.drop j).map (·.input.prevout)).foldl (t.need txs i) l =
        ((ss.drop (j + 1)).map (·.input.prevout)).foldl (t.need txs i)
          (t.need txs i l ss[j].input.prevout) := by
      rw [List.drop_eq_getElem_cons lt', List.map_cons, List.foldl_cons]
    rw [fold] at done
    have kept' := kept
    have loop' := loop
    obtain ⟨-, -, list', count', -, -⟩ := kept
    obtain ⟨most, index, place, inputs, number, cell⟩ := loop
    generalize t.need txs i l ss[j].input.prevout = x at *
    have ready' := ready
    have now := state.now
    unfold needWrites needHolds at now
    xgo_resume 600
    xgo_run 473
    refine ih (j + 1) _ _ heap hs new d room n j t x (by omega) state (by xgo_midway) kept' list
      loop' (by omega) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_
      fun q g heap hs new d room j' x' eq' state mid kept list loop le regs => done q g heap hs new
        d room j' x' eq' state mid kept list loop (by omega) regs
    all_goals simp only [↓readPut]
    · exact fun _ => trivial
    · exact (BitVec.ofNat_add ..).symm

end BtcLean.Impl.ISA.X86.Chain
