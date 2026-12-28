import BtcLean.Impl.ISA.BlockImages.BtcdDecodeAMD64
import BtcLean.Impl.ISA.Symbolic.ByteStrings
import BtcLean.Impl.ISA.RV64.Decode.BufferAt
import BtcLean.Impl.ISA.RV64.Decode.SliceWords
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.BtcdDecode.ReadGlobals
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # The method Read of bytes.Buffer in btcd on x86-64

  Checked claims:

  * `leads_bufferRead`: the method copies the next bytes of the buffer. If
    there are none, it returns the error `io.EOF`.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given count_lt count_ne_zero)
open BtcLean.Impl.ISA.RV64.Decode (BufferAt BufferIs length_sub count_pos mask_keep bytes_shown
  bytes_owned text_nil)
open BtcLean.Impl.ISA.X86.Go Wide

/-- A store leaves the bytes outside its range. -/
private theorem storeLE_miss {n : Nat} {M : Memory} {a v x : Word} (h : ¬Hits (a, n) x) :
    storeLE n M a v x = M x := ite_eq_right h

/-- A range that starts behind another one does not reach into it. -/
private theorem hits_past {a x : Word} {o n k : Nat} (h : Hits (a, k) x) (past : k ≤ o)
    (fit : o + n ≤ 2 ^ 64) : ¬Hits (a + BitVec.ofNat 64 o, n) x := fun g => by
  simp only [Hits] at h g
  have : 0 < n := by omega
  rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at g
  omega

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

/-- What the method leaves behind. The buffer at `b` had the bytes `bs`, and
the method was asked for `n` of them at `a`. -/
def BufferTaken (G : Program) (S : Given) (b a : Word) (n : Nat) (bs : List UInt8)
    (q : Nat → Word) (heap : Memory) : Prop :=
  BufferAt G.base S heap b (bs.drop n) ∧ q 0 = BitVec.ofNat 64 (min n bs.length) ∧
    if bs = [] then q 3 = errorStringTable else q 3 = 0#64 ∧ Symbolic.Bytes heap a (bs.take n)

set_option maxRecDepth 65536 in
/-- The method copies up to `n` bytes to RBX. RAX has the buffer. -/
theorem leads_bufferRead (rt : Runtime G) (gl : ReadGlobals G S)
    (code : Linked G.p BtcdDecodeAMD64.image m) {bs : List UInt8} {n : Nat}
    (ready : Ready G S r m [(r 4 + 8#64, 32), (r 0, 40), (r 3, n)] [] (G.deep + 48) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32))
    (self : Owned (reads G.p) (writes G.p) 8 (r 0, 40))
    (dest : Owned (reads G.p) (writes G.p) 1 (r 3, n)) (count : r 1 = BitVec.ofNat 64 n)
    (pos : 0 < n) (small : n < 2 ^ 32) (buffer : BufferAt G.base S m (r 0) bs) :
    Leads G.p G.lib ⟨btcdAMD64BufferReadBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64BufferReadBase, r, f, m, fs⟩ [(r 4 + 8#64, 32), (r 0, 40), (r 3, n)] 0
        (BufferTaken G S (r 0) (r 3) n bs)) := by
  obtain ⟨d, len, cap, off, ptr, len', cap', off', sum, fit, low, text⟩ := buffer
  xgo_start 40
  xgo_run
  rcases Nat.eq_zero_or_pos bs.length with none | some
  · obtain rfl := List.length_eq_zero_iff.mp none
    rw [List.length_nil, Nat.add_zero] at sum
    subst sum
    rw [ite_eq_right (lt_irrefl _)]
    xgo_run
    rw [ite_eq_right (count_ne_zero (by omega) pos)]
    have shown := gl.errors_shown
    have own := gl.errors_own
    have eof := gl.eof
    xgo_run
    xgo_return
    refine ⟨⟨d, 0, cap, 0, ⟨?_, ?_, ?_, ?_, by simp, Nat.zero_le _, low, ?_⟩⟩, ?_, ?_⟩
    case refine_5 => rw [List.drop_nil]; exact text_nil _
    case refine_6 => rw [List.length_nil, Nat.min_zero]; rfl
    case refine_7 => rw [ite_eq_left rfl]; rfl
    all_goals simp only [readMemory]
  · rw [ite_eq_left ((count_lt (by omega) (by omega)).mpr (by omega))]
    xgo_run
    rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    xgo_run
    rw [mask_keep (by omega) low, length_sub (by omega) (by omega),
      show len - off = bs.length by omega]
    have clamp : (if (BitVec.ofNat 64 bs.length).toInt < (BitVec.ofNat 64 n).toInt then
        BitVec.ofNat 64 bs.length else BitVec.ofNat 64 n) = BitVec.ofNat 64 (min n bs.length) := by
      split <;> rename_i h <;> rw [count_lt (by omega) (by omega)] at h <;> congr 1 <;> omega
    rw [clamp]
    have ne : r 3 ≠ d + BitVec.ofNat 64 off := by
      intro eq
      refine (ready.able (r 3, n) (by simp) (r 3) ?_).2.2 (text.own _ ?_)
      · simpa [Hits] using pos
      · simpa [Hits, eq] using some
    set k := min n bs.length with is
    have own' : Within S.I (d + BitVec.ofNat 64 off, k) := text.own.part (.head (by omega))
    have shown' : Shown (reads G.p) 1 (d + BitVec.ofNat 64 off, k) := by
      simpa using bytes_shown text.shown 0 k (by omega)
    have dest' : Owned (reads G.p) (writes G.p) 1 (r 3, k) := by
      simpa using bytes_owned dest 0 k (by omega)
    have parts := text
    rw [← List.take_append_drop k bs] at parts
    rw [ite_eq_right ne]
    xgo_run
    have before := parts.left.bytes still
    refine leads_have (fun m => Symbolic.Bytes m (d + BitVec.ofNat 64 off) (bs.take k))
      (before.same (n := k) (by simp [is]) (by region)) fun source => ?_
    go_hold own'
    xgo_call rt.memmove _ _ _ _ _ k with q heap copied
    xgo_run
    have positive : 0 < k := by omega
    rw [ite_eq_right (by
      rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega)]
    xgo_run
    xgo_return
    have full : bs ≠ [] := List.length_pos_iff.mp some
    have rest : bs.drop n = bs.drop k := by
      rcases Nat.le_total n bs.length with le | le
      · rw [is, Nat.min_eq_left le]
      · rw [is, Nat.min_eq_right le, List.drop_eq_nil_of_le le, List.drop_length]
    have front : bs.take n = bs.take k := by
      rcases Nat.le_total n bs.length with le | le
      · rw [is, Nat.min_eq_left le]
      · rw [is, Nat.min_eq_right le, List.take_of_length_le le, List.take_length]
    have header : Same (r 0, 24) m heap := fun x hit => by
      have inside : Hits (r 0, 40) x := by
        simp only [Hits] at hit ⊢
        omega
      have off3 : Outside [(r 3, k)] x := outside_iff.mpr fun q mem hit' => by
        obtain rfl := List.mem_singleton.mp mem
        exact separate1 (r 3, n) (by simp) x inside (by simp only [Hits] at hit' ⊢; omega)
      rw [spares (r 0, 40) (by simp) x inside off3]
      have frame' : ¬Hits (r 4 + 18446744073709551568#64, 48) x := fun h =>
        away (r 0, 40) (by simp) x h inside
      have args : ¬Hits (r 4 + 8#64, 32) x := fun h => separate0 (r 0, 40) (by simp) x h inside
      have last : ¬Hits (r 0 + 32#64, 1) x := by
        simp only [Hits] at hit ⊢
        rw [BitVec.toNat_sub] at hit ⊢
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have := x.isLt
        have := (r 0).isLt
        omega
      have inner (q : Word) (n : Nat) (part : Part (q, n) (r 4 + 18446744073709551568#64, 48)) :
          ¬Hits (q, n) x := fun h => frame' (part x h)
      have slot (q : Word) (n : Nat) (part : Part (q, n) (r 4 + 8#64, 32)) :
          ¬Hits (q, n) x := fun h => args (part x h)
      rw [storeLE_miss (inner (r 4 + 18446744073709551568#64) 8 (by region)),
        storeLE_miss (inner (r 4 + 18446744073709551600#64) 8 (by region)),
        storeLE_miss (slot (r 4 + 8#64) 8 (by region)), storeLE_miss last,
        storeLE_miss (slot (r 4 + 16#64) 8 (by region)),
        storeLE_miss (inner (r 4 + 18446744073709551608#64) 8 (by region))]
    have front' : Same (r 0, 24) m (storeLE 1
        (storeLE 8 heap (r 0 + 24#64) (BitVec.ofNat 64 off + BitVec.ofNat 64 k))
        (r 0 + 32#64) 255#64) := fun x hit => by
      rw [storeLE_miss (hits_past (o := 32) hit (by omega) (by omega)),
        storeLE_miss (hits_past (o := 24) hit (by omega) (by omega))]
      exact header x hit
    have data : Same (r 3, k) heap (storeLE 1
        (storeLE 8 heap (r 0 + 24#64) (BitVec.ofNat 64 off + BitVec.ofNat 64 k))
        (r 0 + 32#64) 255#64) := fun x hit => by
      have far (q : Word) (w : Nat) (part : Part (q, w) (r 0, 40)) : ¬Hits (q, w) x := fun h =>
        separate1 (r 3, n) (by simp) x (part x h) (by simp only [Hits] at hit ⊢; omega)
      rw [storeLE_miss (far (r 0 + 32#64) 1 (by region)),
        storeLE_miss (far (r 0 + 24#64) 8 (by region))]
    refine ⟨⟨d, len, cap, off + k, ⟨?_, ?_, ?_, ?_, ?_, fit, low, ?_⟩⟩, ?_, ?_⟩
    case refine_1 => exact (front'.read (by region)).trans ptr
    case refine_2 => exact (front'.read (by region)).trans len'
    case refine_3 => exact (front'.read (by region)).trans cap'
    case refine_4 =>
      simp only [readMemory, BitVec.ofNat_add]
    case refine_5 => rw [rest, List.length_drop]; omega
    case refine_6 =>
      rw [rest]
      have := parts.right
      rwa [List.length_take, Nat.min_eq_left (by omega), BitVec.add_assoc,
        ← BitVec.ofNat_add] at this
    case refine_7 =>
      change BitVec.ofNat 64 k = _
      rfl
    case refine_8 =>
      rw [ite_eq_right full, front]
      exact ⟨rfl, (source.copy (by simp [is]) copied).same (n := k) (by simp [is]) data⟩

end BtcLean.Impl.ISA.X86.BtcdDecode
