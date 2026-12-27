import BtcLean.Impl.ISA.RV64.Chain.MostWork.ChainPlace
import BtcLean.Impl.ISA.RV64.Chain.Received.CallSite
import BtcLean.Impl.ISA.RV64.Chain.Received.DequeAt
import BtcLean.Impl.ISA.RV64.Chain.Received.PairsAt

/-!
  # What `ReceivedBlockTransactions` needs from other functions

  The function uses a queue and a map from the C++ library, and it asks for the list of the
  `Chainstate` objects. The fields are claims about functions of the binary, so each of them
  needs a proof. The claim about `GetAll` is for a node with one `Chainstate`: a node that has
  loaded a snapshot of the coins has two.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The functions that `ReceivedBlockTransactions` calls, apart from the proved ones. No call
costs more than `c` units of the room. -/
structure ReceivedCalls (p : Permissions) (lib : Library) (H : Heap (Data p)) (K : ChainPlace)
    (c : Nat) : Prop where
  /-- `GetAll` writes a list with the one `Chainstate` to A0. -/
  lists : ∀ {r m s}, CallSite p H r m → Owned p.readable p.writable 8 (s, 24) →
    H.Owned m s 24 → Apart (calleeStack r) (s, 24) → r 10 = s → r 11 = K.chainman →
    readLE m (K.chainman + 16#64) 8 = K.state → (∃ k, H.room m (k + c)) →
      Leads p lib ⟨2910508#64, r, m⟩ (Handed H ⟨2910508#64, r, m⟩ [calleeStack r, (s, 24)]
        fun _ heap => ∃ v, Since H [] [calleeStack r, (s, 24)] c m heap ∧ readLE heap s 8 = v ∧
          readLE heap (s + 8#64) 8 = v + 8#64 ∧ readLE heap (s + 16#64) 8 = v + 8#64 ∧
          readLE heap v 8 = K.state ∧ v ≠ 0#64 ∧ H.block heap v 8 ∧
          Owned p.readable p.writable 8 (v, 8) ∧ Unused H m (v, 8))
  /-- `equal_range` returns the first node with the key and the first node behind them. -/
  ranges : ∀ {r m h t key val a k}, CallSite p H r m → PairsAt p H h t key val m →
    (∀ q ∈ pairParts h t.list, Apart (calleeStack r) q) → r 10 + 8#64 = h → r 11 = a →
    Shown p.readable 8 (a, 8) → Apart (calleeStack r) (a, 8) → readLE m a 8 = k →
      Leads p lib ⟨3118202#64, r, m⟩ (Handed H ⟨3118202#64, r, m⟩ [calleeStack r]
        fun q heap => Since H [] [calleeStack r] 0 m heap ∧ ∃ xs ys zs : List Word,
          t.list = xs ++ ys ++ zs ∧ (∀ x ∈ xs, (key x).toNat < k.toNat) ∧ (∀ x ∈ ys, key x = k) ∧
          (∀ x ∈ zs, k.toNat < (key x).toNat) ∧ q 10 = (ys ++ zs).headD h ∧ q 11 = zs.headD h)
  /-- `_M_push_back_aux` adds an element behind the last one if its chunk is full after this
  element. It takes a new chunk, and it may move the table. -/
  pushes : ∀ {r m d s xs a x}, CallSite p H r m → DequeAt p H d s xs m →
    (∀ q ∈ dequeParts d s, Apart (calleeStack r) q) → r 10 = d → r 11 = a →
    Shown p.readable 8 (a, 8) → Apart (calleeStack r) (a, 8) → readLE m a 8 = x →
    (s.offset + xs.length) % 64 = 63 → xs.length < 2 ^ 24 → s.size < 2 ^ 26 →
    (∃ k, H.room m (k + c)) →
      Leads p lib ⟨3117710#64, r, m⟩ (Handed H ⟨3117710#64, r, m⟩
        ((s.table, 8 * s.size) :: [calleeStack r, (d, 80)])
        fun _ heap => ∃ (s' : DequeShape) (n : Word) (gone : List (Word × Nat)),
          DequeAt p H d s' (xs ++ [x]) heap ∧ s'.chunks = s.chunks ++ [n] ∧
          s'.offset = s.offset ∧ s'.size < 2 ^ 26 ∧ s'.size ≤ s.size + xs.length + 64 ∧
          Unused H m (n, 512) ∧ (s'.table = s.table ∧ s'.size = s.size ∨
            Unused H m (s'.table, 8 * s'.size)) ∧ (∀ g ∈ gone, g = (s.table, 8 * s.size)) ∧
          Since H gone [calleeStack r, (d, 80), (s.table, 8 * s.size)] c m heap)
  /-- The destructor of the queue returns its blocks. -/
  clears : ∀ {r m d s xs}, CallSite p H r m → DequeAt p H d s xs m →
    (∀ q ∈ dequeParts d s, Apart (calleeStack r) q) → r 10 = d →
      Leads p lib ⟨3112780#64, r, m⟩ (Handed H ⟨3112780#64, r, m⟩
        (calleeStack r :: (dequeParts d s).tail) fun _ heap =>
          Since H (dequeParts d s).tail [calleeStack r] 0 m heap)
  /-- `_M_emplace_equal` adds the pair at A1 to the map at A0, behind the pairs with the same
  key. -/
  emplaces : ∀ {r m h t key val a k v}, CallSite p H r m → PairsAt p H h t key val m →
    (∀ q ∈ pairParts h t.list, Apart (calleeStack r) q) → r 10 + 8#64 = h → r 11 = a →
    Shown p.readable 8 (a, 16) → Apart (calleeStack r) (a, 16) → readLE m a 8 = k →
    readLE m (a + 8#64) 8 = v → (∃ j, H.room m (j + c)) →
      Leads p lib ⟨1235160#64, r, m⟩ (Handed H ⟨1235160#64, r, m⟩
        (calleeStack r :: pairParts h t.list) fun _ heap =>
          ∃ (t' : Shape) (n : Word) (xs zs : List Word), t.list = xs ++ zs ∧
            t'.list = xs ++ n :: zs ∧ (∀ x ∈ xs, (key x).toNat ≤ k.toNat) ∧
            (∀ x ∈ zs, k.toNat < (key x).toNat) ∧ Unused H m (n, 48) ∧
            PairsAt p H h t' (Function.update key n k) (Function.update val n v) heap ∧
            Since H [] (calleeStack r :: pairParts h t.list) c m heap)

end BtcLean.Impl.ISA.RV64.Chain
