import BtcLean.Impl.ISA.BlockImages.BtcdBlockContextAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.BuilderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Built
import BtcLean.Impl.ISA.RV64.Chain.NumberWords
import BtcLean.Impl.ISA.X86.Chain.BtcdMerkleAdd
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.Shared
import BtcLean.Impl.ISA.X86.Chain.MerkleTypes
import BtcLean.Impl.ISA.X86.Chain.TxState

/-!
  # A data push of btcd's ScriptBuilder on x86-64

  The method addData appends an opcode and the data to the script. Here the script is
  empty, the data has at most five bytes, and no opcode has the data as its number.

  Checked claims:
  * `leads_pushData`: the script is the length byte and the data.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Fresh BuilderAt Built count_ne_zero)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory} {d : Word} {n : Nat}
  {bytes : List UInt8} {f g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- addData copies the data behind the length. The script lies at `e` now. -/
private theorem leads_pushCopy {cost k : Nat} (rt : Runtime G)
    (code : Linked G.p BtcdBlockContextAMD64.image heap)
    (length : bytes.length = n) (few : n ≤ 5) {e : Word} {c : Nat} (enough : n + 1 ≤ c)
    (ready : Ready G S r m [(r 4 + 8#64, 24), (r 0, 40), (d, 5)] [(r 3, n)] (G.deep + 112) cost)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 24), (r 0, 40), (d, 5)], cost, m⟩
      (r 4 + 18446744073709551504#64) G.deep
      [(e, c), (r 4 + 18446744073709551504#64, 112), (r 4 + 8#64, 24), (r 0, 40)]
      [(e, c), (r 4 + 18446744073709551504#64, 112), (r 4 + 8#64, 24), (r 0, 40), (r 4, 8),
        (r 3, n)] [] k heap)
    (apart : Away (e, c) [(r 4 + 18446744073709551504#64, 112), (r 4 + 8#64, 24), (r 0, 40),
      (r 4, 8), (r 3, n)])
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (cells : Owned (reads G.p) (writes G.p) 8 (r 0, 40))
    (array : Owned (reads G.p) (writes G.p) 1 (e, c))
    (fresh : Fresh G.base m heap [(d, 5)] (e, n + 1))
    (shown : Shown (reads G.p) 1 (r 3, n)) (value : Symbolic.Bytes heap (r 3) bytes)
    (first : Symbolic.Bytes heap e [UInt8.ofNat n])
    (fine : readLE heap (r 0 + 24#64) 8 = 0#64) (mid : Midway G 104 r m q heap)
    (at8 : q 8 = 1#64) (at10 : q 10 = e) (at9 : q 9 = BitVec.ofNat 64 (n + 1))
    (at3 : q 3 = r 3) (at1 : q 1 = BitVec.ofNat 64 n)
    (self : readLE heap (r 4 + 8#64) 8 = r 0) :
    Leads G.p G.lib ⟨0x7976a0#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64PushDataBase, r, f, m, fs⟩
        [(r 4 + 8#64, 24), (r 0, 40), (d, 5)] cost fun q heap => q 0 = r 0 ∧
          ∃ d', Built G.base m heap (r 0) (d, 5) d' (n + 1) (UInt8.ofNat n :: bytes)) := by
  have flag := rt.flag
  xgo_resume 104
  xgo_run
  xgo_call rt.memmove _ _ _ _ _ n with q heap copy
  · exact owned_behind array enough
  have one : Symbolic.Bytes heap e [UInt8.ofNat n] :=
    Symbolic.Bytes.same (n := 1) first rfl (by region)
  have two : Symbolic.Bytes heap (e + 1#64) bytes :=
    Symbolic.Bytes.copy (Symbolic.Bytes.same value length (by region)) length.le copy
  have text : Symbolic.Bytes heap e (UInt8.ofNat n :: bytes) :=
    Symbolic.Bytes.append (xs := [_]) one two
  clear one two copy
  xgo_run
  xgo_meet 0x7976f3 [0 ↦ r 0, 2 ↦ e] with q heap
  xgo_run
  xgo_return
  refine ⟨by xtx_fact, e, fresh.later ((now.stores (by region)).held _ (.head _)) (by region),
    owned_start array enough, ?_, ?_, ?_,
    Symbolic.Bytes.same text (by rw [List.length_cons, length]) (by region)⟩
  all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- addData appends the length and the data. -/
private theorem leads_pushTail (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    (code : Linked G.p BtcdBlockContextAMD64.image heap)
    (length : bytes.length = n) (some : 1 ≤ n) (few : n ≤ 5)
    (ready : Ready G S r m [(r 4 + 8#64, 24), (r 0, 40), (d, 5)] [(r 3, n)] (G.deep + 112)
      (G.fee + 24))
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 24), (r 0, 40), (d, 5)], G.fee + 24, m⟩
      (r 4 + 18446744073709551504#64) G.deep
      [(r 4 + 18446744073709551504#64, 112), (r 4 + 8#64, 24), (r 0, 40), (d, 5)]
      [(r 4 + 18446744073709551504#64, 112), (r 4 + 8#64, 24), (r 0, 40), (d, 5), (r 4, 8),
        (r 3, n)] [] (G.fee + 24) heap)
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (cells : Owned (reads G.p) (writes G.p) 8 (r 0, 40))
    (array : Owned (reads G.p) (writes G.p) 1 (d, 5))
    (shown : Shown (reads G.p) 1 (r 3, n)) (value : Symbolic.Bytes heap (r 3) bytes)
    (at_ : BuilderAt heap (r 0) d 0 5) (mid : Midway G 104 r m q heap) (at0 : q 0 = r 0)
    (at3 : q 3 = r 3) (at1 : q 1 = BitVec.ofNat 64 n)
    (self : readLE heap (r 4 + 8#64) 8 = r 0) :
    Leads G.p G.lib ⟨0x79732e#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64PushDataBase, r, f, m, fs⟩
        [(r 4 + 8#64, 24), (r 0, 40), (d, 5)] (G.fee + 24) fun q heap => q 0 = r 0 ∧
          ∃ d', Built G.base m heap (r 0) (d, 5) d' (n + 1) (UInt8.ofNat n :: bytes)) := by
  have flag := rt.flag
  obtain ⟨data, len, cap, fine⟩ := at_
  have own : Within S.I (0x9c8d00#64, 48) := types.byte.own
  have wide : readLE S.start 0x9c8d00#64 8 = 1#64 := types.byte.read 0 8 1 (by decide)
  xgo_resume 104
  xgo_run
  rw [ite_eq_right (by rw [BitVec.toInt_eq_toNat_of_lt] <;> simp only [BitVec.toNat_ofNat] <;>
    omega)]
  xgo_run
  have needed : (1#64 + BitVec.ofNat 64 n).toNat = n + 1 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have sum : 1#64 + BitVec.ofNat 64 n = BitVec.ofNat 64 (n + 1) := by
    rw [Nat.add_comm, BitVec.ofNat_add]
  rw [needed]
  refine leads_have (fun m => Symbolic.Bytes m d [UInt8.ofNat n])
    (byte_stored (by simp; rfl)) fun one => ?_
  by_cases fits : n + 1 ≤ 5
  · rw [ite_eq_left fits]
    have old : Fresh G.base m heap [(d, 5)] (d, n + 1) := fun x hit => by
      have hit' : Hits (d, 5) x := lt_of_lt_of_le (b := n + 1) hit fits
      have able := now.able (d, 5) (by simp) x hit'
      exact ⟨able.1, able.2.1, (now.held (d, 5) (by simp) x hit').live, fun _ => ⟨_, .head _, hit'⟩⟩
    exact leads_pushCopy (k := 0) (c := 5) (e := d) rt code length few (by omega) ready
      (by go_state) (by region) args cells array
      (old.later ((now.stores (by region)).held (d, 5) (by simp)) fun x hit =>
        lt_of_lt_of_le (b := n + 1) hit fits) shown
      (Symbolic.Bytes.same value length (by region)) one (by simp only [readMemory])
      (by xgo_midway) (by xtx_fact) (by xtx_fact) (by simp only [↓readPut, readKnown, sum])
      (by xtx_fact) (by xtx_fact) (by xtx_fact)
  · rw [ite_eq_right fits]
    rename' now => entry
    have now := entry
    xgo_run
    xgo_call msg.growSlice _ _ _ _ _ 1 1 n 5 1 with v heap
      ⟨cap', more, _, len', size', new, mine, copy⟩
    · rw [BitVec.ofNat_add]
    · exact (owned_start array (by decide)).toShown
    rw [Nat.add_comm] at len'
    xgo_run 1280
    refine leads_pushCopy (k := 0) (c := 1 * cap') (e := v 0) rt code length few (by omega)
      ready (by go_state) (by region) args cells
      mine ?_ shown (Symbolic.Bytes.same value length (by region)) ?_ (by simp only [readMemory])
      (by xgo_midway) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
      (by xtx_fact)
    · intro x hit
      have h := entry.fresh (by region) new x (lt_of_lt_of_le (b := n + 1) hit (by omega))
      exact ⟨h.1, h.2.1, h.2.2.1, fun live => by
        obtain ⟨_, mem, _⟩ := h.2.2.2 live
        cases mem⟩
    · exact Symbolic.Bytes.copy (n := 1 * 1) (Symbolic.Bytes.same (n := 1) one rfl (by region))
        le_rfl copy

set_option maxRecDepth 65536 in
/-- addData gets the builder and a slice. -/
theorem leads_pushData (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    (code : Linked G.p BtcdBlockContextAMD64.image m)
    (length : bytes.length = n) (some : 1 ≤ n) (few : n ≤ 5)
    (plain : n = 1 → ∀ x ∈ bytes, 16 < x.toNat ∧ x.toNat ≠ 129)
    (ready : Ready G S r m [(r 4 + 8#64, 24), (r 0, 40), (d, 5)] [(r 3, n)] (G.deep + 112)
      (G.fee + 24))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (cells : Owned (reads G.p) (writes G.p) 8 (r 0, 40))
    (array : Owned (reads G.p) (writes G.p) 1 (d, 5)) (size : r 1 = BitVec.ofNat 64 n)
    (shown : Shown (reads G.p) 1 (r 3, n)) (value : Symbolic.Bytes m (r 3) bytes)
    (at_ : BuilderAt m (r 0) d 0 5) :
    Leads G.p G.lib ⟨btcdAMD64PushDataBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64PushDataBase, r, f, m, fs⟩
        [(r 4 + 8#64, 24), (r 0, 40), (d, 5)] (G.fee + 24) fun q heap => q 0 = r 0 ∧
          ∃ d', Built G.base m heap (r 0) (d, 5) d' (n + 1) (UInt8.ofNat n :: bytes)) := by
  obtain ⟨data, len, cap, fine⟩ := at_
  xgo_start 104
  xgo_run
  rw [ite_eq_right (count_ne_zero (by omega) some)]
  xgo_run
  have one : BitVec.ofNat 64 n = 1#64 ↔ n = 1 := by
    rw [← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat]
    omega
  refine leads_shared 0x79732e#64 (fun u heap => Midway G 104 r m u heap ∧ u 0 = r 0 ∧ u 3 = r 3 ∧
    u 1 = BitVec.ofNat 64 n) (fun u g ⟨mid, at0, at3, at1⟩ => ?_) fun finish => ?_
  · exact leads_pushTail rt msg types code length some few ready (by go_state) args cells array
      shown (Symbolic.Bytes.same value length (by region))
      ⟨by simp only [readMemory], by simp only [readMemory], by simp only [readMemory],
        by simp only [readMemory]⟩ mid at0 at3 at1 (by simp only [readMemory])
  by_cases alone : BitVec.ofNat 64 n = 1#64
  · rw [ite_eq_left alone]
    obtain rfl := one.mp alone
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp length
    obtain ⟨high, other⟩ := plain rfl x (.head _)
    have first := value 0 (Nat.zero_lt_one)
    rw [BitVec.add_zero] at first
    have low : readLE m (r 3) 1 = BitVec.ofNat 64 x.toNat := by
      rw [Btcd.RiscV.readByte, first]
      apply BitVec.eq_of_toNat_eq
      simp
    have lt := x.toNat_lt
    xgo_run
    have narrow : BitVec.setWidth 8 (BitVec.ofNat 64 x.toNat) = BitVec.ofNat 8 x.toNat :=
      BitVec.setWidth_ofNat_of_le (by decide) _
    have byte : (BitVec.ofNat 8 x.toNat).toNat = x.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    rw [narrow, ite_eq_right fun zero => by
      have := congrArg BitVec.toNat zero
      rw [byte] at this
      change x.toNat = 0 at this
      omega]
    xgo_run
    rw [narrow, byte, ite_eq_left high]
    xgo_run
    rw [narrow, ite_eq_right fun same => by
      have := congrArg BitVec.toNat same
      rw [byte] at this
      exact other this]
    exact finish _ _ ⟨by xgo_midway, by xtx_fact, by xtx_fact, by xtx_fact⟩
  · rw [ite_eq_right alone]
    exact finish _ _ ⟨by xgo_midway, by xtx_fact, by xtx_fact, by xtx_fact⟩

end BtcLean.Impl.ISA.X86.Chain
