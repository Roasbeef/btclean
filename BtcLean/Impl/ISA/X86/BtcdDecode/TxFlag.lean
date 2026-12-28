import BtcLean.Impl.ISA.RV64.Decode.OwnNew
import BtcLean.Impl.ISA.RV64.Decode.TxParts
import BtcLean.Impl.ISA.X86.BtcdDecode.TxVersion

/-!
  # The flag of the witnesses in btcd on x86-64

  If the number of inputs is zero, the function reads the flag and then the number of
  inputs. It returns an error if the flag is not one.

  Checked claims: `leads_txFlag` runs the function up to the number of inputs.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Activation Given Now Pool)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaMade ArenaOwn BufferAt Flagged climb)
open BtcLean.Impl.ISA.X86.Go Wide
open BtcLean.Serialize

variable {G : Program} {S : Given} {pool r u : Nat → Word} {start m₀ m : Memory}
  {ws old W : List (Word × Nat)} {cost rate spare k : Nat} {s : Arena} {bs : List UInt8}
  {fl pc fs : Word} {f g : Flags} {out : (Nat → Word) → Memory → Prop}

set_option maxRecDepth 65536 in
/-- A flag that is neither 0 nor 1 is an error. -/
theorem txError_flag (site : TxSite G S pool r start ws old)
    (st : TxState G S r ⟨r 4, ws, cost, m₀⟩ fl rate spare k [(fl, 1)] m s bs)
    (reserve : 8 * G.fee ≤ spare) (shown : Shown (reads G.p) 1 (fl, 1))
    (mid : Midway G 488 r m₀ u m) (u2 : u 2 = fl)
    (fail : ∀ q heap t N, q 0 ≠ 0#64 → ArenaMade G.base m₀ heap (r 11) old N t → out q heap) :
    Leads G.p G.lib ⟨btcdAMD64TxDecodeBase + 442#64, u, g, m, fs⟩
      (Returned G ⟨pc, r, f, m₀, fs⟩ ws cost out) := by
  obtain ⟨now, own, frame, returns, -, -, budget⟩ := st
  have rt := site.lib.rt
  have tables := site.lib.tables
  have ready := site.ready
  obtain ⟨code, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  have own₂ := site.args.spill
  have under : (r 4 + 18446744073709551120#64).toNat ≤ (r 4).toNat := by
    have := ready.stack.low
    have := (r 4).isLt
    bv_omega
  obtain ⟨linked, held⟩ := site.linked now own.pool under
  have type : Within S.I (0xa31180#64, 48) := tables.messageError.own
  have size : readLE S.start 0xa31180#64 8 = 32#64 :=
    tables.messageError.read 0 8 32 (by decide)
  have small : Within S.I (0xb14de0#64, 2048) := tables.small.constant.own
  have small' : Shown (reads G.p) 8 (0xb14de0#64, 2048) := tables.small.shown
  have barrier := rt.flag
  replace now := linked
  xgo_resume 488
  go_hold small
  replace held := held.input small
  xgo_run
  generalize hb : readLE _ fl 1 = b at code ⊢
  have few : b.toNat < 256 := by
    rw [← hb, readLE_toNat _ _ (by decide)]; exact number_lt _ fl 1
  obtain ⟨c, eq, small₂⟩ : ∃ c, b <<< 3 = BitVec.ofNat 64 c ∧ c < 2041 :=
    ⟨8 * b.toNat, by bv_omega, by omega⟩
  rw [eq] at code ⊢
  have shown₂ : Shown (reads G.p) 1 (0xb14de0#64 + BitVec.ofNat 64 c, 1) :=
    RV64.Chain.shown_slice (k := 1) small' (by omega)
  have part : Part (0xb14de0#64 + BitVec.ofNat 64 c, 1) (0xb14de0#64, 2048) :=
    RV64.Chain.part_slice (by omega)
  have inp : Within S.I (0xb14de0#64 + BitVec.ofNat 64 c, 1) := small.part part
  generalize 0xb14de0#64 + BitVec.ofNat 64 c = p at shown₂ inp part code ⊢
  have before := held
  xgo_keep held site.lib.lib.sprintfFlag _ _ _ _ _ p with q heap₂ ⟨short, text, _⟩
  · exact List.forall_mem_cons.mpr ⟨⟨_, .tail _ (.tail _ (.head _)), by region⟩,
      List.forall_mem_cons.mpr ⟨⟨_, .head _, part⟩, fun _ h => (nomatch h)⟩⟩
  replace own := own.keep (held.less fun t mem => ⟨t, .tail _ (.tail _ mem), Part.refl⟩) bytes
    (by region)
  replace held := held.cons_stores before linked.able (by region) text
  xgo_run
  have before₂ := held
  xgo_keep held rt.newObject _ _ _ _ _ 32 8 with v heap₃ ⟨new, obj, _⟩
  replace own := own.keep (held.less fun t mem => ⟨t, .tail _ (.tail _ (.tail _ mem)), Part.refl⟩)
    bytes (by region)
  replace held := held.cons_stores before₂ now.able (by region) new
  xgo_run
  xgo_meet_keep held 0x76b3e6 [0 ↦ v 0, 1 ↦ q 0] with w heap₄
  replace own := own.keep
    (held.less fun t mem => ⟨t, .tail _ (.tail _ (.tail _ (.tail _ mem))), Part.refl⟩)
    bytes (by region)
  xgo_run
  xgo_return
  have after := now.stores (m' := storeLE 8 heap₄ (v 0 + 16#64) (q 0)) (by region)
  have changes : Changes [(v 0, 32)] heap₄ (storeLE 8 heap₄ (v 0 + 16#64) (q 0)) := by region
  have able : ∀ a ∈ [(v 0, 32)], RV64.Go.Able G.base S a := fun a mem =>
    now.able a (by rw [List.mem_singleton.mp mem]; exact List.mem_cons_self ..)
  have same₄ := held.same (w := [(v 0, 32)]) (by region) changes
  have last := held.stores able changes
  have final := own.keep
    (last.less fun t mem => ⟨t, .tail _ (.tail _ (.tail _ (.tail _ mem))), Part.refl⟩)
    same₄ (by region)
  exact fail _ _ s _ (by simp only [readPut]; decide) (site.made final after)

set_option maxRecDepth 65536 in
/-- The function makes room for the flag. If the first count is zero, it reads the flag
and the number of inputs. -/
theorem leads_txFlag (site : TxSite G S pool r start ws old) {n : UInt64}
    (st : TxState G S r ⟨r 4, ws, cost, m₀⟩ fl 64 (spare + 16 * G.fee) k [] m s bs)
    (reserve : 8 * G.fee ≤ spare) (mid : Midway G 488 r m₀ u m) (u0 : u 0 = n.toBitVec)
    (fail : n = 0 → (∀ t, bs = 0x01 :: t → CompactSize.decode t = none) → ∀ q heap t N,
      q 0 ≠ 0#64 → ArenaMade G.base m₀ heap (r 11) old N t → out q heap)
    (next : ∀ fl b c rest heap k' v g, Flagged n bs b c rest →
      TxState G S r ⟨r 4, ws, cost, m₀⟩ fl 64 (spare + 2 * G.fee) k' [(fl, 1)] heap s rest →
      Shown (reads G.p) 1 (fl, 1) → readLE heap fl 1 = b → Same (r 0, 4) m heap →
      Midway G 488 r m₀ v heap → v 1 = c.toBitVec →
      Leads G.p G.lib ⟨btcdAMD64TxDecodeBase + 751#64, v, g, heap, fs⟩
        (Returned G ⟨pc, r, f, m₀, fs⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdAMD64TxDecodeBase + 315#64, u, g, m, fs⟩
      (Returned G ⟨pc, r, f, m₀, fs⟩ ws cost out) := by
  obtain ⟨now, own, frame, returns, buffer, small, budget⟩ := st
  have rt := site.lib.rt
  have tables := site.lib.tables
  have ready := site.ready
  have whole := frame
  obtain ⟨code, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  have own₄ := site.args.self
  have own₅ := site.args.buf
  have under : (r 4 + 18446744073709551120#64).toNat ≤ (r 4).toNat := by
    have := ready.stack.low
    have := (r 4).isLt
    bv_omega
  obtain ⟨linked, held⟩ := site.linked now own.pool under
  have type : Within S.I (0x9d3e00#64, 48) := tables.flag.own
  have size : readLE S.start 0x9d3e00#64 8 = 1#64 := tables.flag.read 0 8 1 (by decide)
  have alive : ∀ mm, Changes [(r 4 + 18446744073709551120#64, 496), (r 4 + 8#64, 64), (r 0, 64),
      (r 1, 40), (r 8, 8), (r 11, 72)] m mm →
      ∀ t ∈ s.open ++ (s.kept ++ []), ∀ x, Hits t x → G.base.heap.live mm x :=
    fun mm stores => (held.stores linked.able stores).live
  xgo_resume 488
  xgo_run
  xgo_keep held rt.newObject _ _ _ _ _ 1 1 with q heap₁ ⟨new₁, held₁, zero₁⟩
  xgo_run 751
  have frame₁ : TxFrame G r (q 0) (storeLE 8 heap₁ (r 4 + 18446744073709551600#64) (q 0)) := by
    refine ⟨code, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
  have buffer₁ := buffer.same (heap := storeLE 8 heap₁ (r 4 + 18446744073709551600#64) (q 0))
    (by region)
  have msg : Same (r 0, 4) m (storeLE 8 heap₁ (r 4 + 18446744073709551600#64) (q 0)) := by
    region
  have blank : readLE (storeLE 8 heap₁ (r 4 + 18446744073709551600#64) (q 0)) (q 0) 1 = 0#64 := by
    have none : readLE heap₁ (q 0) 1 = 0#64 := by
      have := zero₁ 0 Nat.one_pos
      rw [show q 0 + BitVec.ofNat 64 0 = q 0 from BitVec.add_zero _] at this
      rw [BtcLean.Impl.Btcd.RiscV.readByte, this]
      rfl
    x_fact
  replace own := own.keep (held.less fun t mem => ⟨t, .tail _ mem, Part.refl⟩) bytes (by region)
  replace held := held.cons new₁ (alive _ (by region))
  by_cases zero : n = 0
  swap
  · rw [ite_eq_right (show n.toBitVec ≠ 0#64 from fun h => zero (UInt64.toBitVec_inj.mp h))]
    have mine := (own.cons now (by region) (by region)
      (new₁.last (now.held _ (by simp))) (by region) (alive _ (by region)))
    replace now := now.less (w' := txFrame r :: txRanges r) (l' := txFrame r :: txRanges r)
      (n' := []) (by unfold txFrame txRanges; region) (by unfold txFrame txRanges; region)
      (fun _ mem => (nomatch mem)) le_rfl le_rfl
    have self' : Same (r 11, 72) heap₁ (storeLE 8 heap₁ (r 4 + 18446744073709551600#64) (q 0)) := by
      region
    replace mine := mine.stores now (heap := storeLE 8 heap₁ (r 4 + 18446744073709551600#64) (q 0))
      (show Changes [(r 4 + 18446744073709551120#64, 496), (r 4 + 8#64, 64), (r 0, 64),
        (r 1, 40), (r 8, 8), (r 11, 72)] _ _ by region) self'
    replace now := now.stores (m' := storeLE 8 heap₁ (r 4 + 18446744073709551600#64) (q 0))
      (show Changes [(r 4 + 18446744073709551120#64, 496), (r 4 + 8#64, 64), (r 0, 64),
        (r 1, 40), (r 8, 8), (r 11, 72)] _ _ by region)
    xgo_run 751
    refine next (q 0) 0#64 n bs _ _ _ _ (.inl ⟨zero, rfl, rfl, rfl⟩)
      ⟨now, mine, frame₁, returns, buffer₁, small, ?_⟩ held₁.toShown blank msg ?_ ?_
    · omega
    · xgo_midway
    · x_fact
  subst zero
  rw [ite_eq_left (show UInt64.toBitVec 0 = 0#64 from rfl)]
  xgo_run
  xgo_keep held leads_readAtLeast (n := 1) (bs := bs) (cap := 1) rt site.lib.gl tables code
    with q₂ heap₂ got
  · exact buffer.same (by region)
  replace own := own.keep (held.less fun t mem => ⟨t, .tail _ (.tail _ mem), Part.refl⟩) bytes
    (by region)
  by_cases enough : 1 ≤ bs.length
  swap
  · rw [FullRead, ite_eq_right enough] at got
    xgo_run
    rw [ite_eq_right got]
    xgo_run
    xgo_return
    refine fail rfl (fun t eq => ?_) _ _ s [] (by simpa only [readPut] using got)
      (site.made own now)
    rw [eq] at enough
    simp at enough
  rw [FullRead, ite_eq_left enough] at got
  obtain ⟨good, buffer₂, text⟩ := got
  obtain ⟨b, tail, rfl⟩ := List.exists_cons_of_length_pos enough
  have value : readLE heap₂ (q 0) 1 = BitVec.ofNat 64 b.toNat := RV64.Decode.first_byte text
  have mine := (own.cons now (by region) (by region)
    (new₁.last (now.held _ (by simp))) (by region) (alive _ (by region)))
  have frame₂ : TxFrame G r (q 0) heap₂ := by
    refine ⟨code, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
  rw [List.drop_one, List.tail_cons] at buffer₂
  rw [List.length_cons] at small budget
  have msg₂ : Same (r 0, 4) m heap₂ := by region
  xgo_run 751
  have low : BitVec.setWidth 8 (BitVec.ofNat 64 b.toNat) = b.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [low]
  by_cases one : b = 1
  swap
  · rw [ite_eq_right (show b.toBitVec ≠ 1#8 from fun h => one (UInt8.toBitVec_inj.mp h))]
    replace now := now.less (w' := txFrame r :: txRanges r) (l' := txFrame r :: txRanges r)
      (n' := []) (by unfold txFrame txRanges; region) (by unfold txFrame txRanges; region)
      (fun _ mem => (nomatch mem)) le_rfl le_rfl
    refine txError_flag site (rate := 64) (spare := spare) (fl := q 0)
      ⟨now, mine, frame₂, returns, buffer₂, ?_, ?_⟩ reserve held₁.toShown ?_ ?_
      (fail rfl fun t eq => absurd (List.cons.inj eq).1 one)
    · omega
    · rw [Nat.add_mul, Nat.one_mul] at budget
      omega
    · xgo_midway
    · x_fact
  subst one
  rw [ite_eq_left (show (1 : UInt8).toBitVec = 1#8 from rfl)]
  xgo_run
  xgo_keep held leads_readVarInt (bs := tail) rt site.lib.gl site.lib.tables code
    with q₃ heap₃ got₃
  · exact buffer₂.same (by region)
  replace own := own.keep (held.less fun t mem => ⟨t, .tail _ (.tail _ mem), Part.refl⟩) bytes
    (by region)
  unfold VarIntOut at got₃
  rcases found : CompactSize.decode tail with _ | ⟨c, left⟩
  · rw [found] at got₃
    xgo_run
    rw [ite_eq_right got₃]
    xgo_run
    xgo_return
    refine fail rfl (fun t eq => ?_) _ _ s [] (by simpa only [readPut] using got₃)
      (site.made own now)
    rw [← (List.cons.inj eq).2]
    exact found
  rw [found] at got₃
  obtain ⟨yes, buffer₃, count⟩ := got₃
  have less := RV64.Decode.count_takes found
  have paid := Nat.mul_le_mul_right G.fee less
  rw [Nat.succ_mul] at paid
  rw [Nat.add_mul, Nat.one_mul] at budget
  replace mine := (own.cons now (by region) (by region)
    (new₁.last (now.held _ (by simp))) (by region) (alive _ (by region)))
  have msg₃ : Same (r 0, 4) m heap₃ := by region
  have frame₃ : TxFrame G r (q 0) heap₃ := by
    refine ⟨code, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
  replace now := now.less (w' := txFrame r :: txRanges r) (l' := txFrame r :: txRanges r)
    (n' := []) (by unfold txFrame txRanges; region) (by unfold txFrame txRanges; region)
    (fun _ mem => (nomatch mem)) le_rfl le_rfl
  xgo_run 751
  refine next (q 0) 1#64 c left _ _ _ _ (.inr ⟨rfl, rfl, tail, rfl, found⟩)
    ⟨now, mine, frame₃, returns, buffer₃, ?_, ?_⟩ held₁.toShown ?_ msg₃ ?_ ?_
  · omega
  · omega
  · have one : readLE heap₂ (q 0) 1 = 1#64 := value
    x_fact
    rfl
  · xgo_midway
  · simp only [↓readPut]

end BtcLean.Impl.ISA.X86.BtcdDecode
