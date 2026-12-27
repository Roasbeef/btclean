import BtcLean.Impl.ISA.RV64.Decode.CountBytes
import BtcLean.Impl.ISA.RV64.Decode.ReadAtLeast
import BtcLean.Impl.ISA.RV64.Decode.VarIntErrors

/-!
  # The function ReadVarIntBuf in btcd on RV64

  Checked claims:

  * `leads_readVarInt`: the function returns the number that the decoder of the
    specification gives. It returns an error exactly if the decoder refuses.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

/-- The function returns the number `x`, or an error. -/
def VarIntOut (G : Program) (S : Given) (b : Word) (x : Option (UInt64 × List UInt8))
    (q : Nat → Word) (heap : Memory) : Prop :=
  match x with
  | some (v, rest) => q 11 = 0#64 ∧ BufferAt G S heap b rest ∧ q 10 = v.toBitVec
  | none => q 11 ≠ 0#64

set_option maxRecDepth 65536 in
/-- The marker 253 comes before a number of two bytes. -/
private theorem varInt_two (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    {t : List UInt8}
    (ready : Ready G S r m [(r 2 + 8#64, 48), (r 11, 40), (r 13, 8)] []
      (G.deep + 48 + 64 + 152) (3 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48))
    (self : Owned G.p.readable G.p.writable 8 (r 11, 40))
    (dest : Owned G.p.readable G.p.writable 1 (r 13, 8)) {u : Nat → Word} {heap : Memory}
    (state : VarIntState G S r m u heap) (at_ : u 12 = r 13)
    (buffer : BufferAt G S heap (r 11) t) :
    Leads G.p G.lib ⟨btcdRV64ReadVarIntBase + 114#64, u, heap⟩
      (Returned G ⟨btcdRV64ReadVarIntBase, r, m⟩ [(r 2 + 8#64, 48), (r 11, 40), (r 13, 8)]
        (3 * G.fee) (VarIntOut G S (r 11) (CompactSize.decode (253 :: t)))) := by
  have fail := varIntError_two rt gl tables ready
  obtain ⟨now, code, jumps, back, top, thread', table, self', dest', len', cap'⟩ := state
  have destₙ := bytes_owned dest 0 2 (by omega)
  rw [BitVec.add_zero] at destₙ
  go_rest 152
  go_run
  go_call leads_readAtLeast (n := 2) (bs := t) (cap := 8) rt gl tables code with q heap got
  go_run
  by_cases enough : 2 ≤ t.length
  · rw [FullRead, ite_eq_left enough] at got
    obtain ⟨good, buffer', copied⟩ := got
    rw [ite_eq_left good]
    go_run
    rw [two_bytes]
    by_cases least : 253 ≤ (readLE heap (r 13) 2).toNat
    · rw [ite_eq_left (by omega)]
      go_run
      go_return
      rw [count_two enough copied, ite_eq_left least]
      exact ⟨by rv_fact, buffer', by rv_fact⟩
    · rw [ite_eq_right (by omega)]
      rw [count_two enough copied, ite_eq_right least]
      refine fail _ _ ⟨now, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  · rw [FullRead, ite_eq_right enough] at got
    rw [ite_eq_right got]
    go_run
    go_return
    rw [count_short (n := 2) (by decide) enough]
    exact got

set_option maxRecDepth 65536 in
/-- The marker 254 comes before a number of four bytes. -/
private theorem varInt_four (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    {t : List UInt8}
    (ready : Ready G S r m [(r 2 + 8#64, 48), (r 11, 40), (r 13, 8)] []
      (G.deep + 48 + 64 + 152) (3 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48))
    (self : Owned G.p.readable G.p.writable 8 (r 11, 40))
    (dest : Owned G.p.readable G.p.writable 1 (r 13, 8)) {u : Nat → Word} {heap : Memory}
    (state : VarIntState G S r m u heap) (at_ : u 12 = r 13)
    (buffer : BufferAt G S heap (r 11) t) :
    Leads G.p G.lib ⟨btcdRV64ReadVarIntBase + 386#64, u, heap⟩
      (Returned G ⟨btcdRV64ReadVarIntBase, r, m⟩ [(r 2 + 8#64, 48), (r 11, 40), (r 13, 8)]
        (3 * G.fee) (VarIntOut G S (r 11) (CompactSize.decode (254 :: t)))) := by
  have fail := varIntError_four rt gl tables ready
  obtain ⟨now, code, jumps, back, top, thread', table, self', dest', len', cap'⟩ := state
  have destₙ := bytes_owned dest 0 4 (by omega)
  rw [BitVec.add_zero] at destₙ
  go_rest 152
  go_run
  go_call leads_readAtLeast (n := 4) (bs := t) (cap := 8) rt gl tables code with q heap got
  go_run
  by_cases enough : 4 ≤ t.length
  · rw [FullRead, ite_eq_left enough] at got
    obtain ⟨good, buffer', copied⟩ := got
    rw [ite_eq_left good]
    go_run
    rw [four_bytes]
    by_cases least : 65536 ≤ (readLE heap (r 13) 4).toNat
    · rw [ite_eq_left (by omega)]
      go_run
      go_return
      rw [count_four enough copied, ite_eq_left least]
      exact ⟨by rv_fact, buffer', by rv_fact⟩
    · rw [ite_eq_right (by omega)]
      rw [count_four enough copied, ite_eq_right least]
      refine fail _ _ ⟨now, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  · rw [FullRead, ite_eq_right enough] at got
    rw [ite_eq_right got]
    go_run
    go_return
    rw [count_short (n := 4) (by decide) enough]
    exact got

set_option maxRecDepth 65536 in
/-- The marker 255 comes before a number of eight bytes. -/
private theorem varInt_eight (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    {t : List UInt8}
    (ready : Ready G S r m [(r 2 + 8#64, 48), (r 11, 40), (r 13, 8)] []
      (G.deep + 48 + 64 + 152) (3 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48))
    (self : Owned G.p.readable G.p.writable 8 (r 11, 40))
    (dest : Owned G.p.readable G.p.writable 1 (r 13, 8)) {u : Nat → Word} {heap : Memory}
    (state : VarIntState G S r m u heap) (at_ : u 12 = r 13)
    (eight : u 5 = 8#64)
    (buffer : BufferAt G S heap (r 11) t) :
    Leads G.p G.lib ⟨btcdRV64ReadVarIntBase + 682#64, u, heap⟩
      (Returned G ⟨btcdRV64ReadVarIntBase, r, m⟩ [(r 2 + 8#64, 48), (r 11, 40), (r 13, 8)]
        (3 * G.fee) (VarIntOut G S (r 11) (CompactSize.decode (255 :: t)))) := by
  have fail := varIntError_eight rt gl tables ready
  obtain ⟨now, code, jumps, back, top, thread', table, self', dest', len', cap'⟩ := state
  have destₙ := bytes_owned dest 0 8 (by omega)
  rw [BitVec.add_zero] at destₙ
  go_rest 152
  go_run
  go_call leads_readAtLeast (n := 8) (bs := t) (cap := 8) rt gl tables code with q heap got
  go_run
  by_cases enough : 8 ≤ t.length
  · rw [FullRead, ite_eq_left enough] at got
    obtain ⟨good, buffer', copied⟩ := got
    rw [ite_eq_left good]
    go_run
    rw [eight_bytes]
    by_cases least : 4294967296 ≤ (readLE heap (r 13) 8).toNat
    · rw [ite_eq_right (by omega)]
      go_run
      go_return
      rw [count_eight enough copied, ite_eq_left least]
      exact ⟨by rv_fact, buffer', by rv_fact⟩
    · rw [ite_eq_left (by omega)]
      rw [count_eight enough copied, ite_eq_right least]
      refine fail _ _ ⟨now, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  · rw [FullRead, ite_eq_right enough] at got
    rw [ite_eq_right got]
    go_run
    go_return
    rw [count_short (n := 8) (by decide) enough]
    exact got

set_option maxRecDepth 65536 in
/-- The function reads a number from the buffer at X11. X13 has a scratch buffer of
eight bytes. -/
theorem leads_readVarInt (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdDecodeRV64.image m) {bs : List UInt8}
    (ready : Ready G S r m [(r 2 + 8#64, 48), (r 11, 40), (r 13, 8)] []
      (G.deep + 48 + 64 + 152) (3 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48))
    (self : Owned G.p.readable G.p.writable 8 (r 11, 40))
    (dest : Owned G.p.readable G.p.writable 1 (r 13, 8)) (table : r 10 = bufferReaderTable)
    (len : r 14 = 8#64) (space : r 15 = 8#64) (buffer : BufferAt G S m (r 11) bs) :
    Leads G.p G.lib ⟨btcdRV64ReadVarIntBase, r, m⟩
      (Returned G ⟨btcdRV64ReadVarIntBase, r, m⟩ [(r 2 + 8#64, 48), (r 11, 40), (r 13, 8)]
        (3 * G.fee) (VarIntOut G S (r 11) (CompactSize.decode bs))) := by
  have one := bytes_owned dest 0 1 (by omega)
  rw [BitVec.add_zero] at one
  go_start 152
  go_run
  go_call leads_readAtLeast (n := 1) (bs := bs) (cap := 8) rt gl tables code with q heap got
  · exact buffer.same (by region)
  go_run
  by_cases enough : 1 ≤ bs.length
  · rw [FullRead, ite_eq_left enough] at got
    obtain ⟨good, buffer', copied⟩ := got
    rw [ite_eq_left good]
    obtain - | ⟨h, t⟩ := bs
    · simp at enough
    have first := first_byte copied
    rw [List.drop_one, List.tail_cons] at buffer'
    go_run
    by_cases two : h = 253
    · subst two
      rw [ite_eq_left (by decide)]
      exact varInt_two rt gl tables ready spill self dest
        ⟨now, code, jumps, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, by rv_fact⟩ (by rv_fact) buffer'
    rw [ite_eq_right fun same : 253#64 = BitVec.ofNat 64 h.toNat =>
      two (byte_eq (k := 253) same)]
    go_run
    by_cases four : h = 254
    · subst four
      rw [ite_eq_left (by decide)]
      exact varInt_four rt gl tables ready spill self dest
        ⟨now, code, jumps, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, by rv_fact⟩ (by rv_fact) buffer'
    rw [ite_eq_right fun same : 254#64 = BitVec.ofNat 64 h.toNat =>
      four (byte_eq (k := 254) same)]
    go_run
    by_cases eight : h = 255
    · subst eight
      rw [ite_eq_left (by decide)]
      exact varInt_eight rt gl tables ready spill self dest
        ⟨now, code, jumps, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, by rv_fact⟩ (by rv_fact) (by rv_fact) buffer'
    rw [ite_eq_right fun same : 255#64 = BitVec.ofNat 64 h.toNat =>
      eight (byte_eq (k := 255) same)]
    go_run
    go_return
    have small : h.toNat < 253 := by
      have lt := h.toNat_lt
      have a : h.toNat ≠ 253 := fun no => two (UInt8.toNat_inj.mp no)
      have b : h.toNat ≠ 254 := fun no => four (UInt8.toNat_inj.mp no)
      have c : h.toNat ≠ 255 := fun no => eight (UInt8.toNat_inj.mp no)
      omega
    rw [count_small small]
    refine ⟨by rv_fact, buffer', ?_⟩
    change BitVec.ofNat 64 h.toNat = _
    exact BitVec.eq_of_toNat_eq (by simp)
  · rw [FullRead, ite_eq_right enough] at got
    rw [ite_eq_right got]
    go_run
    go_return
    obtain rfl := List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)
    exact got

end BtcLean.Impl.ISA.RV64.Decode
