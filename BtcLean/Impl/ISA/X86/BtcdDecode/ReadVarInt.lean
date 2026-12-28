import BtcLean.Impl.ISA.RV64.Decode.CountBytes
import BtcLean.Impl.ISA.X86.BtcdDecode.ReadAtLeast
import BtcLean.Impl.ISA.X86.BtcdDecode.VarIntErrors

/-!
  # The function ReadVarIntBuf in btcd on x86-64

  Checked claims:

  * `leads_readVarInt`: the function returns the number that the decoder of the
    specification gives. It returns an error exactly if the decoder refuses.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.RV64.Decode (BufferAt first_byte byte_eq count_small count_two count_four
  count_eight count_short bytes_owned)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

/-- The function returns the number `x`, or an error. -/
def VarIntOut (G : Program) (S : Given) (b : Word) (x : Option (UInt64 × List UInt8))
    (q : Nat → Word) (heap : Memory) : Prop :=
  match x with
  | some (v, rest) => q 3 = 0#64 ∧ BufferAt G.base S heap b rest ∧ q 0 = v.toBitVec
  | none => q 3 ≠ 0#64

set_option maxRecDepth 65536 in
/-- The marker 253 comes before a number of two bytes. -/
private theorem varInt_two (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    {t : List UInt8}
    (ready : Ready G S r m [(r 4 + 8#64, 48), (r 3, 40), (r 7, 8)] []
      (G.deep + 56 + 72 + 160) (3 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48))
    (self : Owned (reads G.p) (writes G.p) 8 (r 3, 40))
    (dest : Owned (reads G.p) (writes G.p) 1 (r 7, 8)) {u : Nat → Word} {heap : Memory}
    {g : Flags} (state : VarIntState G S r m u heap) (at_ : u 1 = r 7)
    (buffer : BufferAt G.base S heap (r 3) t) :
    Leads G.p G.lib ⟨btcdAMD64ReadVarIntBase + 174#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ReadVarIntBase, r, f, m, fs⟩ [(r 4 + 8#64, 48), (r 3, 40), (r 7, 8)]
        (3 * G.fee) (VarIntOut G S (r 3) (CompactSize.decode (253 :: t)))) := by
  have fail := varIntError_two rt gl tables ready (f := f) (fs := fs)
  obtain ⟨now, code, mid, table, self', dest', len', cap'⟩ := state
  have destₙ := bytes_owned dest 0 2 (by omega)
  rw [BitVec.add_zero] at destₙ
  xgo_resume 152
  xgo_run
  xgo_call leads_readAtLeast (n := 2) (bs := t) (cap := 8) rt gl tables code with q heap got
  · exact buffer.same (by region)
  xgo_run
  by_cases enough : 2 ≤ t.length
  · rw [FullRead, ite_eq_left enough] at got
    obtain ⟨good, buffer', copied⟩ := got
    rw [ite_eq_left good]
    xgo_run
    by_cases least : 253 ≤ (readLE heap (r 7) 2).toNat
    · rw [ite_eq_left least]
      xgo_run
      xgo_return
      rw [count_two enough copied, ite_eq_left least]
      exact ⟨by simp only [↓readPut], buffer', by simp only [↓readPut]⟩
    · rw [ite_eq_right least]
      rw [count_two enough copied, ite_eq_right least]
      refine fail _ _ _ ⟨?_, ?_, by xgo_midway, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try simp only [readMemory]
      all_goals assumption
  · rw [FullRead, ite_eq_right enough] at got
    rw [ite_eq_right got]
    xgo_run
    xgo_return
    rw [count_short (n := 2) (by decide) enough]
    simp only [VarIntOut, ↓readPut]
    exact got

set_option maxRecDepth 65536 in
/-- The marker 254 comes before a number of four bytes. -/
private theorem varInt_four (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    {t : List UInt8}
    (ready : Ready G S r m [(r 4 + 8#64, 48), (r 3, 40), (r 7, 8)] []
      (G.deep + 56 + 72 + 160) (3 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48))
    (self : Owned (reads G.p) (writes G.p) 8 (r 3, 40))
    (dest : Owned (reads G.p) (writes G.p) 1 (r 7, 8)) {u : Nat → Word} {heap : Memory}
    {g : Flags} (state : VarIntState G S r m u heap) (at_ : u 1 = r 7)
    (buffer : BufferAt G.base S heap (r 3) t) :
    Leads G.p G.lib ⟨btcdAMD64ReadVarIntBase + 521#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ReadVarIntBase, r, f, m, fs⟩ [(r 4 + 8#64, 48), (r 3, 40), (r 7, 8)]
        (3 * G.fee) (VarIntOut G S (r 3) (CompactSize.decode (254 :: t)))) := by
  have fail := varIntError_four rt gl tables ready (f := f) (fs := fs)
  obtain ⟨now, code, mid, table, self', dest', len', cap'⟩ := state
  have destₙ := bytes_owned dest 0 4 (by omega)
  rw [BitVec.add_zero] at destₙ
  xgo_resume 152
  xgo_run
  xgo_call leads_readAtLeast (n := 4) (bs := t) (cap := 8) rt gl tables code with q heap got
  · exact buffer.same (by region)
  xgo_run
  by_cases enough : 4 ≤ t.length
  · rw [FullRead, ite_eq_left enough] at got
    obtain ⟨good, buffer', copied⟩ := got
    rw [ite_eq_left good]
    xgo_run
    by_cases least : 65536 ≤ (readLE heap (r 7) 4).toNat
    · rw [ite_eq_left least]
      xgo_run
      xgo_return
      rw [count_four enough copied, ite_eq_left least]
      exact ⟨by simp only [↓readPut], buffer', by simp only [↓readPut]⟩
    · rw [ite_eq_right least]
      rw [count_four enough copied, ite_eq_right least]
      refine fail _ _ _ ⟨?_, ?_, by xgo_midway, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try simp only [readMemory]
      all_goals assumption
  · rw [FullRead, ite_eq_right enough] at got
    rw [ite_eq_right got]
    xgo_run
    xgo_return
    rw [count_short (n := 4) (by decide) enough]
    simp only [VarIntOut, ↓readPut]
    exact got

set_option maxRecDepth 65536 in
/-- The marker 255 comes before a number of eight bytes. -/
private theorem varInt_eight (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    {t : List UInt8}
    (ready : Ready G S r m [(r 4 + 8#64, 48), (r 3, 40), (r 7, 8)] []
      (G.deep + 56 + 72 + 160) (3 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48))
    (self : Owned (reads G.p) (writes G.p) 8 (r 3, 40))
    (dest : Owned (reads G.p) (writes G.p) 1 (r 7, 8)) {u : Nat → Word} {heap : Memory}
    {g : Flags} (state : VarIntState G S r m u heap) (at_ : u 1 = r 7)
    (eight : u 8 = 8#64)
    (buffer : BufferAt G.base S heap (r 3) t) :
    Leads G.p G.lib ⟨btcdAMD64ReadVarIntBase + 866#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ReadVarIntBase, r, f, m, fs⟩ [(r 4 + 8#64, 48), (r 3, 40), (r 7, 8)]
        (3 * G.fee) (VarIntOut G S (r 3) (CompactSize.decode (255 :: t)))) := by
  have fail := varIntError_eight rt gl tables ready (f := f) (fs := fs)
  obtain ⟨now, code, mid, table, self', dest', len', cap'⟩ := state
  have destₙ := bytes_owned dest 0 8 (by omega)
  rw [BitVec.add_zero] at destₙ
  xgo_resume 152
  xgo_run
  xgo_call leads_readAtLeast (n := 8) (bs := t) (cap := 8) rt gl tables code with q heap got
  · exact buffer.same (by region)
  xgo_run
  by_cases enough : 8 ≤ t.length
  · rw [FullRead, ite_eq_left enough] at got
    obtain ⟨good, buffer', copied⟩ := got
    rw [ite_eq_left good]
    xgo_run
    by_cases least : (readLE heap (r 7) 8).toNat < 4294967296
    · rw [ite_eq_left least]
      rw [count_eight enough copied, ite_eq_right (Nat.not_le.mpr least)]
      refine fail _ _ _ ⟨?_, ?_, by xgo_midway, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try simp only [readMemory]
      all_goals assumption
    · rw [ite_eq_right least]
      xgo_run
      xgo_return
      rw [count_eight enough copied, ite_eq_left (Nat.not_lt.mp least)]
      exact ⟨by simp only [↓readPut], buffer', by simp only [↓readPut]⟩
  · rw [FullRead, ite_eq_right enough] at got
    rw [ite_eq_right got]
    xgo_run
    xgo_return
    rw [count_short (n := 8) (by decide) enough]
    simp only [VarIntOut, ↓readPut]
    exact got

set_option maxRecDepth 65536 in
/-- The function reads a number from the buffer at RBX. RDI has a scratch buffer of
eight bytes. -/
theorem leads_readVarInt (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    (code : Linked G.p BtcdDecodeAMD64.image m) {bs : List UInt8}
    (ready : Ready G S r m [(r 4 + 8#64, 48), (r 3, 40), (r 7, 8)] []
      (G.deep + 56 + 72 + 160) (3 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48))
    (self : Owned (reads G.p) (writes G.p) 8 (r 3, 40))
    (dest : Owned (reads G.p) (writes G.p) 1 (r 7, 8)) (table : r 0 = bufferReaderTable)
    (len : r 6 = 8#64) (space : r 8 = 8#64) (buffer : BufferAt G.base S m (r 3) bs) :
    Leads G.p G.lib ⟨btcdAMD64ReadVarIntBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ReadVarIntBase, r, f, m, fs⟩ [(r 4 + 8#64, 48), (r 3, 40), (r 7, 8)]
        (3 * G.fee) (VarIntOut G S (r 3) (CompactSize.decode bs))) := by
  have one := bytes_owned dest 0 1 (by omega)
  rw [BitVec.add_zero] at one
  xgo_start 152
  xgo_run
  xgo_call leads_readAtLeast (n := 1) (bs := bs) (cap := 8) rt gl tables code with q heap got
  · exact buffer.same (by region)
  xgo_run
  by_cases enough : 1 ≤ bs.length
  · rw [FullRead, ite_eq_left enough] at got
    obtain ⟨good, buffer', copied⟩ := got
    rw [ite_eq_left good]
    obtain - | ⟨h, t⟩ := bs
    · simp at enough
    have first := first_byte copied
    rw [List.drop_one, List.tail_cons] at buffer'
    xgo_run
    have narrow : BitVec.setWidth 8 (BitVec.ofNat 64 h.toNat) = h.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
      have := h.toNat_lt
      omega
    rw [narrow]
    by_cases two : h = 253
    · subst two
      rw [ite_eq_left (by decide)]
      refine varInt_two rt gl tables ready spill self dest ⟨?_, ?_, by xgo_midway, ?_, ?_, ?_,
        ?_, ?_⟩ ?_ buffer'
      all_goals try simp only [↓readPut, readMemory]
      all_goals try assumption
    rw [ite_eq_right fun same : h.toBitVec = 253#8 => two (UInt8.toBitVec_inj.mp same)]
    xgo_run
    by_cases four : h = 254
    · subst four
      rw [ite_eq_left (by decide)]
      refine varInt_four rt gl tables ready spill self dest ⟨?_, ?_, by xgo_midway, ?_, ?_, ?_,
        ?_, ?_⟩ ?_ buffer'
      all_goals try simp only [↓readPut, readMemory]
      all_goals try assumption
    rw [ite_eq_right fun same : h.toBitVec = 254#8 => four (UInt8.toBitVec_inj.mp same)]
    xgo_run
    by_cases eight : h = 255
    · subst eight
      rw [ite_eq_left (by decide)]
      refine varInt_eight rt gl tables ready spill self dest ⟨?_, ?_, by xgo_midway, ?_, ?_, ?_,
        ?_, ?_⟩ ?_ ?_ buffer'
      all_goals try simp only [↓readPut, readMemory]
      all_goals try assumption
    rw [ite_eq_right fun same : h.toBitVec = 255#8 => eight (UInt8.toBitVec_inj.mp same)]
    xgo_run
    xgo_return
    have small : h.toNat < 253 := by
      have lt := h.toNat_lt
      have a : h.toNat ≠ 253 := fun no => two (UInt8.toNat_inj.mp no)
      have b : h.toNat ≠ 254 := fun no => four (UInt8.toNat_inj.mp no)
      have c : h.toNat ≠ 255 := fun no => eight (UInt8.toNat_inj.mp no)
      omega
    rw [count_small small]
    refine ⟨by simp only [↓readPut], buffer', ?_⟩
    simp only [↓readPut]
    apply BitVec.eq_of_toNat_eq
    have := h.toNat_lt
    simp
  · rw [FullRead, ite_eq_right enough] at got
    rw [ite_eq_right got]
    xgo_run
    xgo_return
    obtain rfl := List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)
    exact got

end BtcLean.Impl.ISA.X86.BtcdDecode
