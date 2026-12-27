import BtcLean.Impl.ISA.RV64.Decode.CountBytes
import BtcLean.Impl.ISA.RV64.Decode.ReadAtLeast

/-!
  # The function readOutPointBuf of btcd on RV64

  The function reads the previous output of a transaction input: a hash of 32
  bytes and an index of four bytes.

  Checked claims:

  * `leads_readOutPoint`: the function copies 36 bytes to the structure and
    takes them from the buffer. It returns an error if the buffer has fewer
    bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The function fills the outpoint at X14 from the buffer at X11. X15 has a scratch
buffer of eight bytes. -/
theorem leads_readOutPoint (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    (code : Linked G.p BtcdDecodeRV64.image m) {bs : List UInt8}
    (ready : Ready G S r m [(r 2 + 8#64, 56), (r 11, 40), (r 14, 36), (r 15, 8)] []
      (G.deep + 48 + 64 + 56) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (self : Owned G.p.readable G.p.writable 8 (r 11, 40))
    (dest : Owned G.p.readable G.p.writable 4 (r 14, 36))
    (buf : Owned G.p.readable G.p.writable 1 (r 15, 8)) (table : r 10 = bufferReaderTable)
    (space : r 17 = 8#64) (buffer : BufferAt G S m (r 11) bs) :
    Leads G.p G.lib ⟨btcdRV64ReadOutPointBase, r, m⟩
      (Returned G ⟨btcdRV64ReadOutPointBase, r, m⟩
        [(r 2 + 8#64, 56), (r 11, 40), (r 14, 36), (r 15, 8)] 0 fun q heap =>
          if 36 ≤ bs.length then q 10 = 0#64 ∧ BufferAt G S heap (r 11) (bs.drop 36) ∧
            Symbolic.Bytes heap (r 14) (bs.take 36)
          else q 10 ≠ 0#64) := by
  have hash := bytes_owned dest 0 32 (by omega)
  have four := bytes_owned buf 0 4 (by omega)
  rw [BitVec.add_zero] at hash four
  go_start 56
  go_run
  go_call leads_readAtLeast (n := 32) (bs := bs) (cap := 32) rt gl tables code with q heap got
  · exact buffer.same (by region)
  go_run
  by_cases enough : 32 ≤ bs.length
  · rw [FullRead, ite_eq_left enough] at got
    obtain ⟨good, buffer', copied⟩ := got
    rw [ite_eq_left good]
    go_run
    go_call leads_readAtLeast (n := 4) (bs := bs.drop 32) (cap := 8) rt gl tables code
      with q heap got'
    go_run
    by_cases more : 4 ≤ (bs.drop 32).length
    · rw [FullRead, ite_eq_left more] at got'
      obtain ⟨good', buffer'', copied'⟩ := got'
      rw [ite_eq_left good']
      go_run
      rw [four_join]
      go_return
      rw [List.length_drop] at more
      rw [ite_eq_left (by omega)]
      rw [List.drop_drop] at buffer''
      refine ⟨by rv_fact, buffer''.same (by region), ?_⟩
      rw [show 36 = 32 + 4 from rfl, List.take_add]
      have size : (bs.take 32).length = 32 := by simp [enough]
      refine (copied.same size (by region)).append ?_
      rw [size]
      exact bytes_four (by rwa [List.length_drop]) copied'
    · rw [FullRead, ite_eq_right more] at got'
      rw [ite_eq_right got']
      go_run
      go_return
      rw [List.length_drop] at more
      rw [ite_eq_right (by omega)]
      exact got'
  · rw [FullRead, ite_eq_right enough] at got
    rw [ite_eq_right got]
    go_run
    go_return
    rw [ite_eq_right (by omega)]
    exact got

end BtcLean.Impl.ISA.RV64.Decode
