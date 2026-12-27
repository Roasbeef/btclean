import BtcLean.Impl.ISA.BlockImages.BtcdDecodeRV64
import BtcLean.Impl.ISA.RV64.Decode.BufferAt
import BtcLean.Impl.ISA.RV64.Decode.GoRest
import BtcLean.Impl.ISA.RV64.Decode.ReadGlobals
import BtcLean.Impl.ISA.RV64.Decode.SliceWords
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # The method Read of bytes.Buffer in btcd on RV64

  Checked claims:

  * `leads_bufferRead`: the method copies the next bytes of the buffer. If
    there are none, it returns the error `io.EOF`.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

/-- What the method leaves behind. -/
def BufferTaken (G : Program) (S : Given) (b a : Word) (n : Nat) (bs : List UInt8)
    (q : Nat → Word) (heap : Memory) : Prop :=
  BufferAt G S heap b (bs.drop n) ∧ q 10 = BitVec.ofNat 64 (min n bs.length) ∧
    if bs = [] then q 11 = errorStringTable else q 11 = 0#64 ∧ Symbolic.Bytes heap a (bs.take n)

set_option maxRecDepth 65536 in
/-- The method knows how many bytes it copies. -/
private theorem leads_copyOut (rt : Runtime G) {heap : Memory}
    (code : Linked G.p BtcdDecodeRV64.image heap) {bs : List UInt8} {n len cap off : Nat} {d : Word}
    (ready : Ready G S r m [(r 2 + 8#64, 32), (r 10, 40), (r 11, n)] [] (G.deep + 40) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32))
    (self : Owned G.p.readable G.p.writable 8 (r 10, 40))
    (dest : Owned G.p.readable G.p.writable 1 (r 11, n)) (pos : 0 < n) (some : 0 < bs.length)
    (small : n < 2 ^ 32)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 32), (r 10, 40), (r 11, n)], 0, m⟩
      (r 2 + 18446744073709551576#64) G.deep
      [(r 2 + 18446744073709551576#64, 40), (r 2 + 8#64, 32), (r 10, 40), (r 11, n)]
      [(r 2 + 18446744073709551576#64, 40), (r 2 + 8#64, 32), (r 10, 40), (r 11, n)] [] 0 heap)
    (buffer : BufferIs G S heap (r 10) d len cap off bs)
    (back : readLE heap (r 2 + 18446744073709551576#64) 8 = r 1) {u : Nat → Word}
    (u2 : u 2 = r 2 + 18446744073709551576#64) (u7 : u 7 = d + BitVec.ofNat 64 off)
    (u10 : u 10 = r 10) (u11 : u 11 = r 11) (u27 : u 27 = G.thread)
    (u5 : u 5 = BitVec.ofNat 64 (min n bs.length)) :
    Leads G.p G.lib ⟨btcdRV64BufferReadBase + 154#64, u, heap⟩
      (Returned G ⟨btcdRV64BufferReadBase, r, m⟩ [(r 2 + 8#64, 32), (r 10, 40), (r 11, n)] 0
        (BufferTaken G S (r 10) (r 11) n bs)) := by
  obtain ⟨ptr, len', cap', off', sum, fit, low, text⟩ := buffer
  have shown := text.shown
  have own := text.own
  go_rest 40
  have ne : r 11 ≠ d + BitVec.ofNat 64 off := by
    intro eq
    refine (ready.able (r 11, n) (by simp) (r 11) ?_).2.2 (own _ ?_)
    · simpa [Hits] using pos
    · simpa [Hits, eq] using some
  set k := min n bs.length with is
  have own' : Within S.I (d + BitVec.ofNat 64 off, k) := own.part (.head (by omega))
  have shown' : Shown G.p.readable 1 (d + BitVec.ofNat 64 off, k) := by
    simpa using bytes_shown shown 0 k (by omega)
  have dest' : Owned G.p.readable G.p.writable 1 (r 11, k) := by
    simpa using bytes_owned dest 0 k (by omega)
  have parts := text
  rw [← List.take_append_drop k bs] at parts
  go_run
  rw [ite_eq_right ne]
  go_hold own'
  go_run
  have before := parts.left.bytes still
  refine leads_have (fun m => Symbolic.Bytes m (d + BitVec.ofNat 64 off) (bs.take k))
    (before.same (n := k) (by simp [is]) (by region)) fun source => ?_
  go_call rt.memmove _ _ _ k with q heap copied
  go_run
  rw [ite_eq_right (count_pos (by omega) (by omega))]
  go_run
  go_return
  have full : bs ≠ [] := List.length_pos_iff.mp some
  have rest : bs.drop n = bs.drop k := by
    rcases Nat.le_total n bs.length with le | le
    · rw [is, Nat.min_eq_left le]
    · rw [is, Nat.min_eq_right le, List.drop_eq_nil_of_le le, List.drop_length]
  have front : bs.take n = bs.take k := by
    rcases Nat.le_total n bs.length with le | le
    · rw [is, Nat.min_eq_left le]
    · rw [is, Nat.min_eq_right le, List.take_of_length_le le, List.take_length]
  refine ⟨⟨d, len, cap, off + k, ⟨?_, ?_, ?_, ?_, ?_, fit, low, ?_⟩⟩, ?_, ?_⟩
  all_goals try (rv_fact; done)
  · rv_fact
    go_word
  · rw [rest, List.length_drop]
    omega
  · rw [rest]
    have := parts.right
    rwa [List.length_take, Nat.min_eq_left (by omega), BitVec.add_assoc, ← BitVec.ofNat_add] at this
  · change _ = BitVec.ofNat 64 k
    rv_fact
  · rw [ite_eq_right full, front]
    exact ⟨by rv_fact, (source.copy (by simp [is]) copied).same (n := k) (by simp [is])
      (by region)⟩

set_option maxRecDepth 65536 in
/-- The method copies up to `n` bytes to X11. X10 has the buffer. -/
theorem leads_bufferRead (rt : Runtime G) (gl : ReadGlobals G S)
    (code : Linked G.p BtcdDecodeRV64.image m) {bs : List UInt8} {n : Nat}
    (ready : Ready G S r m [(r 2 + 8#64, 32), (r 10, 40), (r 11, n)] [] (G.deep + 40) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32))
    (self : Owned G.p.readable G.p.writable 8 (r 10, 40))
    (dest : Owned G.p.readable G.p.writable 1 (r 11, n)) (count : r 12 = BitVec.ofNat 64 n)
    (pos : 0 < n) (small : n < 2 ^ 32) (buffer : BufferAt G S m (r 10) bs) :
    Leads G.p G.lib ⟨btcdRV64BufferReadBase, r, m⟩
      (Returned G ⟨btcdRV64BufferReadBase, r, m⟩ [(r 2 + 8#64, 32), (r 10, 40), (r 11, n)] 0
        (BufferTaken G S (r 10) (r 11) n bs)) := by
  obtain ⟨d, len, cap, off, ptr, len', cap', off', sum, fit, low, text⟩ := buffer
  go_start 40
  go_run
  rcases Nat.eq_zero_or_pos bs.length with none | some
  · obtain rfl := List.length_eq_zero_iff.mp none
    rw [List.length_nil, Nat.add_zero] at sum
    subst sum
    rw [ite_eq_right (lt_irrefl _)]
    go_run
    rw [ite_eq_right (count_ne_zero (by omega) pos)]
    have shown := gl.errors_shown
    have own := gl.errors_own
    have eof := gl.eof
    go_run
    go_return
    refine ⟨⟨d, 0, cap, 0, ⟨?_, ?_, ?_, ?_, by simp, Nat.zero_le _, low, ?_⟩⟩, ?_, ?_⟩
    all_goals try rv_fact
    · rw [List.drop_nil]
      exact text_nil _
    · rw [List.length_nil, Nat.min_zero]
    · simp
  · rw [ite_eq_left ((count_lt (by omega) (by omega)).mpr (by omega))]
    go_run
    rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    go_run
    rw [mask_keep (by omega) low, length_sub (by omega) (by omega),
      show len - off = bs.length by omega]
    by_cases less : bs.length < n
    · rw [ite_eq_left ((count_lt (by omega) (by omega)).mpr less)]
      refine leads_copyOut rt code ready spill self dest pos some small (by go_state) ⟨by rv_fact,
        by rv_fact, by rv_fact, by rv_fact, sum, fit, low, text⟩ (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) ?_
      rw [Nat.min_eq_right (by omega)]
      rv_fact
    · rw [ite_eq_right ((count_lt (by omega) (by omega)).not.mpr less)]
      go_run 154
      refine leads_copyOut rt code ready spill self dest pos some small (by go_state) ⟨by rv_fact,
        by rv_fact, by rv_fact, by rv_fact, sum, fit, low, text⟩ (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) ?_
      rw [Nat.min_eq_left (by omega)]
      rv_fact

end BtcLean.Impl.ISA.RV64.Decode
