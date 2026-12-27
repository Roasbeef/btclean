import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.HeightStart

/-!
  # The expected coinbase height in ContextualCheckBlock of Core on RV64

  Checked claims:
  * `height`: the function builds the script `CScript() << nHeight`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (coinbaseHeightPrefix)
open BtcLean.Script.ScriptNum (magnitudeBytes)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u v : Nat → Word} {cell b : Word} {n cap spent : Nat} {bytes low : List UInt8} {top : UInt8}
  {post : State → Prop}

/-- The bytes of a height above 16 in the script. -/
theorem large_height (large : 16 < n) (small : n < 2 ^ 31)
    (split : magnitudeBytes n = low ++ [top]) :
    low.length + 1 ≤ 4 ∧ coinbaseHeightPrefix n =
      if top.toNat < 128 then UInt8.ofNat (low ++ [top]).length :: (low ++ [top])
      else UInt8.ofNat (low ++ [top] ++ [0]).length :: (low ++ [top] ++ [0]) := by
  have len := Script.ScriptNum.magnitudeBytes_length_le (n := n) (k := 4) (by omega)
  rw [split, List.length_append, List.length_singleton] at len
  refine ⟨len, ?_⟩
  unfold coinbaseHeightPrefix Consensus.pushInt64
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold Script.ScriptNum.encode
  rw [Int.natAbs_natCast, split, List.reverse_append]
  simp only [List.reverse_singleton, List.singleton_append, List.reverse_reverse]
  have push (data : List UInt8) (few : data.length ≤ 5) :
      Script.pushEncoding data = UInt8.ofNat data.length :: data := by
    unfold Script.pushEncoding
    exact ite_eq_left (by omega)
  have neg : ¬(n : Int) < 0 := by omega
  rw [ite_eq_right neg, ite_eq_right neg]
  split
  · rw [push _ (by simp; omega)]
  · rw [push _ (by simp; omega), List.append_assoc]
    rfl

/-- The function copies the bytes into the script and frees their block. -/
theorem heightEnd (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488) (cover : lib.Covers (heapLibrary H))
    (moves : lib.Covers (moveLibrary p)) (some : 0 < bytes.length) (few : bytes.length ≤ 5)
    (now : Spelled p lib H cell r v m spent bytes b cap u heap)
    (next : ∀ u heap,
      Expected p lib H cell r v m spent (UInt8.ofNat bytes.length :: bytes) u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 472#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1410#64, u, heap⟩ post := by
  refine pushLength stack stackTaken moves now some few fun u heap now => ?_
  refine copyStart stack stackTaken moves now some few
    fun u heap host code held edge size first u2 u8 u15 u23 u24 u26 kept => ?_
  refine copyBytes stack stackTaken some few host code held edge size first u2 u8 u15 u23 u24 u26
    kept fun u heap host code held edge text u2 u24 u26 kept => ?_
  exact dropBytes stack stackTaken cover (by rw [List.length_cons]; omega) host code held edge text
    u2 u24 u26 kept next

/-- The expected start of the coinbase input. -/
theorem height (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488) (cover : lib.Covers (heapLibrary H))
    (moves : lib.Covers (moveLibrary p)) (space : ∃ j, H.room m (j + 6)) (small : n < 2 ^ 31)
    (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m) (u2 : u 2 = r 2 - 800#64)
    (u8 : u 8 = BitVec.ofNat 64 n) (kept : Keeps steady u v)
    (next : ∀ u heap, Expected p lib H cell r v m 6 (coinbaseHeightPrefix n) u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 472#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 428#64, u, m⟩ post := by
  obtain ⟨j, space⟩ := space
  refine heightStart stack stackTaken small host code u2 u8 kept
    (fun u heap _ now => next u heap { now with since := now.since.less (by omega) })
    fun u heap large now u22 u23 => ?_
  obtain ⟨low, top, split, -⟩ := Script.ScriptNum.magnitudeBytes_eq_append (n := n) (by omega)
  have ⟨len, script⟩ := large_height large small split
  refine digits stack stackTaken cover moves ⟨j, room_fewer (n := 1) space⟩ n (by omega) (by omega)
    (by rw [split]; simp; omega) now u22 u23 fun u heap b cap now u22 => ?_
  rw [List.nil_append, split] at now
  have few := now.few
  refine signTest stack stackTaken small now u22 (fun u heap plain now => ?_)
    fun u heap high now u24 u15 => ?_
  · rw [ite_eq_left plain] at script
    refine heightEnd stack stackTaken cover moves (by simp) (by simp; omega) now fun u heap now =>
      next u heap ?_
    rw [script]
    exact { now with since := now.since.less (by omega) }
  · rw [ite_eq_right (by omega)] at script
    have finish {k spent : Nat} {b : Word} {u : Nat → Word} {heap : Memory} (le : spent ≤ 6)
        (now : Spelled p lib H cell r v m spent (low ++ [top] ++ [0]) b k u heap) :
        Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1410#64, u, heap⟩ post := by
      refine heightEnd stack stackTaken cover moves (by simp) (by simp; omega) now fun u heap now =>
        next u heap ?_
      rw [script]
      exact { now with since := now.since.less le }
    rcases Nat.lt_or_ge (low ++ [top]).length cap with left | full
    · exact signPlaced stackTaken now left few u24 u15 fun u heap now => finish (by omega) now
    · obtain rfl : cap = (low ++ [top]).length := Nat.le_antisymm full now.held.fit
      refine signGrown stack stackTaken cover moves ⟨j, room_fewer (n := 4 - low.length) ?_⟩ now
        (by simp; omega) u24 u15 fun u heap d k now => finish (by omega) now
      rwa [show j + (low.length + 1 + 1) + (4 - low.length) = j + 6 from by omega]

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
