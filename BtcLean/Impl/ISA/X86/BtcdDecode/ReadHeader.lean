import BtcLean.Impl.ISA.RV64.Decode.CountBytes
import BtcLean.Impl.ISA.RV64.Parse.HeaderDecode
import BtcLean.Impl.ISA.X86.BtcdDecode.HeaderIn
import BtcLean.Impl.ISA.X86.BtcdDecode.ReadAtLeast

/-!
  # The function readBlockHeaderBuf of btcd on x86-64

  The function reads the six fields of a block header.

  Checked claims:

  * `leads_readHeader`: the function returns the header that the specification
    decodes, or an error if the buffer has too few bytes.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.RV64.Decode (BufferAt bytes_owned field_word stored_word)
open BtcLean.Impl.ISA.RV64 (Parse.header_fields Parse.header_none)
open BtcLean.Impl.ISA.X86.Go Wide
open BtcLean.Serialize

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

/-- The function filled the structure at `a`, or it returns an error. -/
def HeaderOut (G : Program) (S : Given) (b a : Word) (x : Option (BlockHeader × List UInt8))
    (q : Nat → Word) (heap : Memory) : Prop :=
  match x with
  | some (h, rest) => q 0 = 0#64 ∧ BufferAt G.base S heap b rest ∧ HeaderIn heap a h
  | none => q 0 ≠ 0#64

set_option hygiene false in
/-- Read `n` bytes. Too few bytes end the function with an error. -/
local macro "field " bs:term " size " n:num cap:num " as " heap:ident part:ident :
    tactic => `(tactic| (
  xgo_call leads_readAtLeast (n := $n) (bs := $bs) (cap := $cap) rt gl tables code
    with q $heap got
  try exact buffer.same (by region)
  xgo_run
  by_cases enough : $n ≤ ($bs).length
  swap
  · rw [FullRead, ite_eq_right enough] at got
    rw [ite_eq_right got]
    xgo_run
    xgo_return
    try rw [List.length_drop] at enough
    rw [Parse.header_none (by omega)]
    exact got
  rw [FullRead, ite_eq_left enough] at got
  obtain ⟨good, buffer', $part⟩ := got
  replace buffer := buffer'
  try rw [List.drop_drop] at buffer
  try rw [List.length_drop] at enough
  rw [ite_eq_left good]
  xgo_run))

set_option maxHeartbeats 1000000 in
-- The function has six reads in a row, and each one has a path for its error.
set_option maxRecDepth 65536 in
/-- The function fills the header at RDI from the buffer at RBX. RSI has a scratch
buffer of eight bytes. -/
theorem leads_readHeader (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    (code : Linked G.p BtcdDecodeAMD64.image m) {bs : List UInt8}
    (ready : Ready G S r m [(r 4 + 8#64, 56), (r 3, 40), (r 7, 104), (r 6, 8)] []
      (G.deep + 56 + 72 + 64) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (self : Owned (reads G.p) (writes G.p) 8 (r 3, 40))
    (dest : Owned (reads G.p) (writes G.p) 8 (r 7, 104))
    (buf : Owned (reads G.p) (writes G.p) 1 (r 6, 8)) (table : r 0 = bufferReaderTable)
    (space : r 9 = 8#64) (buffer : BufferAt G.base S m (r 3) bs) :
    Leads G.p G.lib ⟨btcdAMD64ReadHeaderBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ReadHeaderBase, r, f, m, fs⟩
        [(r 4 + 8#64, 56), (r 3, 40), (r 7, 104), (r 6, 8)] 0
        (HeaderOut G S (r 3) (r 7) (Codec.decode bs))) := by
  have first := bytes_owned dest 4 32 (by omega)
  have second := bytes_owned dest 36 32 (by omega)
  have four := bytes_owned buf 0 4 (by omega)
  rw [BitVec.add_zero] at four
  have zone := gl.zone
  have zone_shown := gl.zone_shown
  have zone_own := gl.zone_own
  have flag := rt.flag
  xgo_start 56
  xgo_run
  field bs size 4 8 as heap₀ version
  field (bs.drop 4) size 32 32 as heap₁ previous
  field (bs.drop 36) size 32 32 as heap₂ root
  field (bs.drop 68) size 4 8 as heap₃ time
  xgo_meet 0x755485 [1 ↦ r 6, 9 ↦ localZone, 10 ↦ r 7] with q heap₄
  xgo_run
  field (bs.drop 72) size 4 8 as heap₅ bits
  field (bs.drop 76) size 4 8 as heap₆ nonce
  xgo_return
  obtain ⟨x, found, version', previous', root', time', bits', nonce'⟩ :=
    Parse.header_fields (bs := bs) (by omega)
  replace version := (version' _ _ version).trans (field_word _)
  replace time := (time' _ _ time).trans (field_word _)
  replace bits := (bits' _ _ bits).trans (field_word _)
  replace nonce := (nonce' _ _ nonce).trans (field_word _)
  rw [found]
  refine ⟨by x_fact, buffer.same (by region), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · x_fact
    exact stored_word _
  · rw [previous']
    exact previous.same (n := 32) (by simp; omega) (by region)
  · rw [root']
    exact root.same (n := 32) (by simp; omega) (by region)
  · x_fact
  · x_fact
    exact (BitVec.ofNat_add _ _).symm
  · x_fact
  · x_fact
    exact stored_word _
  · x_fact
    exact stored_word _

end BtcLean.Impl.ISA.X86.BtcdDecode
