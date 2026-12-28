import BtcLean.Impl.ISA.RV64.Decode.CountBytes
import BtcLean.Impl.ISA.X86.BtcdDecode.ReadAtLeast

/-!
  # The function readOutPointBuf of btcd on x86-64

  The function reads the previous output of a transaction input: a hash of 32
  bytes and an index of four bytes.

  Checked claims:

  * `leads_readOutPoint`: the function copies 36 bytes to the structure and
    takes them from the buffer. It returns an error if the buffer has fewer
    bytes.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.RV64.Decode (BufferAt bytes_owned bytes_four)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The function fills the outpoint at RSI from the buffer at RBX. R8 has a scratch
buffer of eight bytes. -/
theorem leads_readOutPoint (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    (code : Linked G.p BtcdDecodeAMD64.image m) {bs : List UInt8}
    (ready : Ready G S r m [(r 4 + 8#64, 56), (r 3, 40), (r 6, 36), (r 8, 8)] []
      (G.deep + 56 + 72 + 64) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (self : Owned (reads G.p) (writes G.p) 8 (r 3, 40))
    (dest : Owned (reads G.p) (writes G.p) 4 (r 6, 36))
    (buf : Owned (reads G.p) (writes G.p) 1 (r 8, 8)) (table : r 0 = bufferReaderTable)
    (space : r 10 = 8#64) (buffer : BufferAt G.base S m (r 3) bs) :
    Leads G.p G.lib ⟨btcdAMD64ReadOutPointBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ReadOutPointBase, r, f, m, fs⟩
        [(r 4 + 8#64, 56), (r 3, 40), (r 6, 36), (r 8, 8)] 0 fun q heap =>
          if 36 ≤ bs.length then q 0 = 0#64 ∧ BufferAt G.base S heap (r 3) (bs.drop 36) ∧
            Symbolic.Bytes heap (r 6) (bs.take 36)
          else q 0 ≠ 0#64) := by
  have hash := bytes_owned dest 0 32 (by omega)
  have four := bytes_owned buf 0 4 (by omega)
  rw [BitVec.add_zero] at hash four
  xgo_start 56
  xgo_run
  xgo_call leads_readAtLeast (n := 32) (bs := bs) (cap := 32) rt gl tables code with q heap got
  · exact buffer.same (by region)
  xgo_run
  by_cases enough : 32 ≤ bs.length
  · rw [FullRead, ite_eq_left enough] at got
    obtain ⟨good, buffer', copied⟩ := got
    rw [ite_eq_left good]
    xgo_run
    xgo_call leads_readAtLeast (n := 4) (bs := bs.drop 32) (cap := 8) rt gl tables code
      with q heap got'
    · exact buffer'.same (by region)
    xgo_run
    by_cases more : 4 ≤ (bs.drop 32).length
    · rw [FullRead, ite_eq_left more] at got'
      obtain ⟨good', buffer'', copied'⟩ := got'
      rw [ite_eq_left good']
      xgo_run
      xgo_return
      rw [List.length_drop] at more
      rw [ite_eq_left (by omega)]
      rw [List.drop_drop] at buffer''
      refine ⟨trivial, buffer''.same (by region), ?_⟩
      rw [show 36 = 32 + 4 from rfl, List.take_add]
      have size : (bs.take 32).length = 32 := by simp [enough]
      refine (copied.same size (by region)).append ?_
      rw [size]
      exact bytes_four (by rwa [List.length_drop]) copied'
    · rw [FullRead, ite_eq_right more] at got'
      rw [ite_eq_right got']
      xgo_run
      xgo_return
      rw [List.length_drop] at more
      rw [ite_eq_right (by omega)]
      exact got'
  · rw [FullRead, ite_eq_right enough] at got
    rw [ite_eq_right got]
    xgo_run
    xgo_return
    rw [ite_eq_right (by omega)]
    exact got

end BtcLean.Impl.ISA.X86.BtcdDecode
