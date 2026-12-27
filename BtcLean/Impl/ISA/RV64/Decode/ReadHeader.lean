import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Decode.CountBytes
import BtcLean.Impl.ISA.RV64.Decode.HeaderIn
import BtcLean.Impl.ISA.RV64.Decode.ReadAtLeast
import BtcLean.Impl.ISA.RV64.Parse.HeaderDecode

/-!
  # The function readBlockHeaderBuf of btcd on RV64

  The function reads the six fields of a block header.

  Checked claims:

  * `leads_readHeader`: the function returns the header that the specification
    decodes, or an error if the buffer has too few bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go
open BtcLean.Serialize

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

/-- The function filled the structure at `a`, or it returns an error. -/
def HeaderOut (G : Program) (S : Given) (b a : Word) (x : Option (BlockHeader × List UInt8))
    (q : Nat → Word) (heap : Memory) : Prop :=
  match x with
  | some (h, rest) => q 10 = 0#64 ∧ BufferAt G S heap b rest ∧ HeaderIn heap a h
  | none => q 10 ≠ 0#64

set_option hygiene false in
/-- Read `n` bytes. Too few bytes end the function with an error. -/
local macro "field " bs:term " size " n:num cap:num " as " heap:ident part:ident :
    tactic => `(tactic| (
  go_call leads_readAtLeast (n := $n) (bs := $bs) (cap := $cap) rt gl tables code with q $heap got
  try exact buffer.same (by region)
  by_cases enough : $n ≤ ($bs).length
  swap
  · rw [FullRead, ite_eq_right enough] at got
    go_run
    rw [ite_eq_right got]
    go_run
    go_return
    try rw [List.length_drop] at enough
    rw [Parse.header_none (by omega)]
    exact got
  rw [FullRead, ite_eq_left enough] at got
  obtain ⟨good, buffer', $part⟩ := got
  replace buffer := buffer'
  try rw [List.drop_drop] at buffer
  try rw [List.length_drop] at enough
  go_run))

-- The function has one long path without calls, and each of its 80 stores needs a check.
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 65536 in
/-- The function fills the header at X13 from the buffer at X11. X14 has a scratch
buffer of eight bytes. -/
theorem leads_readHeader (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdDecodeRV64.image m)
    {bs : List UInt8}
    (ready : Ready G S r m [(r 2 + 8#64, 56), (r 11, 40), (r 13, 104), (r 14, 8)] []
      (G.deep + 48 + 64 + 56) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (self : Owned G.p.readable G.p.writable 8 (r 11, 40))
    (dest : Owned G.p.readable G.p.writable 8 (r 13, 104))
    (buf : Owned G.p.readable G.p.writable 1 (r 14, 8)) (table : r 10 = bufferReaderTable)
    (space : r 16 = 8#64) (buffer : BufferAt G S m (r 11) bs) :
    Leads G.p G.lib ⟨btcdRV64ReadHeaderBase, r, m⟩
      (Returned G ⟨btcdRV64ReadHeaderBase, r, m⟩
        [(r 2 + 8#64, 56), (r 11, 40), (r 13, 104), (r 14, 8)] 0
        (HeaderOut G S (r 11) (r 13) (Codec.decode bs))) := by
  have first := bytes_owned dest 4 32 (by omega)
  have second := bytes_owned dest 36 32 (by omega)
  have four := bytes_owned buf 0 4 (by omega)
  rw [BitVec.add_zero] at four
  have zone := gl.zone
  have zone_shown := gl.zone_shown
  have zone_own := gl.zone_own
  have barrier := rt.flag
  go_start 56
  go_run
  field bs size 4 8 as heap₀ version
  rw [four_join] at code jumps ⊢
  field (bs.drop 4) size 32 32 as heap₁ previous
  field (bs.drop 36) size 32 32 as heap₂ root
  field (bs.drop 68) size 4 8 as heap₃ time
  rw [four_bytes] at code jumps ⊢
  go_meet 0x29d0f4 [7 ↦ r 13, 6 ↦ localZone, 12 ↦ r 14] with q heap₄
  go_run
  field (bs.drop 72) size 4 8 as heap₅ bits
  rw [four_join] at code jumps ⊢
  field (bs.drop 76) size 4 8 as heap₆ nonce
  rw [four_join]
  go_return
  obtain ⟨x, found, version', previous', root', time', bits', nonce'⟩ :=
    Parse.header_fields (bs := bs) (by omega)
  replace version := (version' _ _ version).trans (field_word _)
  replace time := (time' _ _ time).trans (field_word _)
  replace bits := (bits' _ _ bits).trans (field_word _)
  replace nonce := (nonce' _ _ nonce).trans (field_word _)
  rw [found]
  refine ⟨by rv_fact, buffer.same (by region), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rv_fact
    exact stored_word _
  · rw [previous']
    exact previous.same (n := 32) (by simp; omega) (by region)
  · rw [root']
    exact root.same (n := 32) (by simp; omega) (by region)
  · rv_fact
  · rv_fact
    exact (BitVec.ofNat_add _ _).symm
  · rv_fact
  · rv_fact
    exact stored_word _
  · rv_fact
    exact stored_word _

end BtcLean.Impl.ISA.RV64.Decode
