import BtcLean.Impl.ISA.RV64.Decode.CopyStart
import BtcLean.Impl.ISA.RV64.Decode.OpenWindows
import BtcLean.Impl.ISA.RV64.Decode.Outputs

/-!
  # The witness flag of a transaction

  Checked claims:

  * `txError_flag`: a flag that is neither 0 nor 1 is an error.
  * `leads_txFlag`: the function makes room for the flag. If the first count is zero, it reads
    the flag and the number of inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m : Memory}
  {ws old W : List (Word × Nat)} {f pc : Word} {cost rate spare k : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8} {u : Nat → Word}

/-- One byte is less than 256. -/
theorem one_lt (m : Memory) (a : Word) : (readLE m a 1).toNat < 256 := by
  rw [readLE_toNat _ _ (by decide)]
  exact number_lt m a 1

set_option maxRecDepth 65536 in
/-- A flag that is neither 0 nor 1 is an error. -/
theorem txError_flag (site : TxSite G S pool r start ws old)
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare k [(f, 1)] m s bs)
    (reserve : 8 * G.fee ≤ spare) (shown : Shown G.p.readable 1 (f, 1))
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread) (u5 : u 5 = f)
    (fail : ∀ q heap t N, q 10 ≠ 0#64 → ArenaMade G m₀ heap (r 8) old N t → out q heap) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 322#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨now, own, frame, -, -, budget⟩ := st
  have rt := site.lib.rt
  have tables := site.lib.tables
  have ready := site.ready
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txErrorFlag.loaded (code .txDecode)
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  have own₂ := site.args.spill
  go_rest 480
  have type : Within S.I (0x509aa0#64, 48) := tables.messageError.own
  have size : readLE S.start 0x509aa0#64 8 = 32#64 :=
    tables.messageError.read 0 8 32 (by decide)
  have small : Within S.I (0x5e53e0#64, 2048) := tables.small.constant.own
  have small' : Shown G.p.readable 8 (0x5e53e0#64, 2048) := tables.small.shown
  have barrier := rt.flag
  go_hold small
  have hold := own.pool.input small
  go_run 4
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  obtain ⟨b, value⟩ : ∃ b, b = readLE (storeLE 8 (storeLE 8 m (r 2 + 18446744073709551592#64) 0#64)
    (r 2 + 18446744073709551600#64) 0#64) f 1 := ⟨_, rfl⟩
  have low : b.toNat < 256 := by
    rw [value]
    exact one_lt _ _
  go_run 8
  rw [← value]
  go_run 30
  obtain ⟨c, eq, few⟩ : ∃ c, b <<< 3 = BitVec.ofNat 64 c ∧ c < 2041 :=
    ⟨8 * b.toNat, by bv_omega, by omega⟩
  rw [eq, BitVec.add_comm _ 0x5e53e0#64]
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  have live := hold.live
  go_keep hold site.lib.lib.sprintfFlag _ _ _ (0x5e53e0#64 + BitVec.ofNat 64 c) with q heap₂ ⟨short, text, _⟩
  · rv_fact
  · rw [Symbolic.read_eight]
  · exact RV64.Chain.shown_slice (k := 1) small' (by omega)
  replace own := own.keep (hold.less (by region)) bytes (by region)
  replace hold := hold.cons text live
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  replace live := hold.live
  go_keep hold rt.newObject _ _ _ 32 8 with v heap₃ ⟨new, obj, _⟩
  replace own := own.keep (hold.less (by region)) bytes (by region)
  replace hold := hold.cons new live
  go_run
  go_meet_keep hold 0x2ac03a [10 ↦ v 10] with w heap₄
  replace own := own.keep (hold.less (by region)) bytes (by region)
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  go_return
  exact fail _ _ s _ (by simp only [readPut]; decide) (site.made own now)

/-- The result of the count and the flag. If the first count `n` is not zero, it is the number of
inputs. Otherwise the flag 1 and the number of inputs follow. -/
def Flagged (n : UInt64) (bs : List UInt8) (b : Word) (c : UInt64) (rest : List UInt8) : Prop :=
  (n ≠ 0 ∧ b = 0#64 ∧ c = n ∧ rest = bs) ∨
    (n = 0 ∧ b = 1#64 ∧ ∃ t, bs = 0x01 :: t ∧ CompactSize.decode t = some (c, rest))

set_option maxRecDepth 65536 in
/-- The function makes room for the flag. If the first count is zero, it reads the flag and the
number of inputs. -/
theorem leads_txFlag (site : TxSite G S pool r start ws old) {n : UInt64}
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 (spare + 16 * G.fee) k [] m s bs)
    (reserve : 8 * G.fee ≤ spare) (u2 : u 2 = r 2 + 18446744073709551136#64)
    (u27 : u 27 = G.thread) (u10 : u 10 = n.toBitVec)
    (fail : n = 0 → (∀ t, bs = 0x01 :: t → CompactSize.decode t = none) → ∀ q heap t N,
      q 10 ≠ 0#64 → ArenaMade G m₀ heap (r 8) old N t → out q heap)
    (next : ∀ f b c rest heap k' v, Flagged n bs b c rest →
      TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 (spare + 2 * G.fee) k' [(f, 1)] heap s rest →
      Shown G.p.readable 1 (f, 1) → readLE heap f 1 = b → Same (r 10, 4) m heap →
      v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread → v 5 = c.toBitVec →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 532#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 256#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨now, own, frame, buffer, small, budget⟩ := st
  have rt := site.lib.rt
  have tables := site.lib.tables
  have ready := site.ready
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txVersion.loaded (code .txDecode)
  have near₂ := txSecondCount.loaded (code .txDecode)
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  have own₄ := site.args.self
  have own₅ := site.args.buf
  go_rest 480
  have type : Within S.I (0x4acb00#64, 48) := tables.flag.own
  have size : readLE S.start 0x4acb00#64 8 = 1#64 := tables.flag.read 0 8 1 (by decide)
  have hold := own.pool
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep hold same (by region)
  have live := hold.live
  go_keep hold rt.newObject _ _ _ 1 1 with q heap₁ ⟨new₁, held₁, zero₁⟩
  replace own := own.keep (hold.less (by region)) bytes (by region)
  replace hold := hold.cons new₁ live
  go_run 116
  refine leads_hold hold now (by region) (by region) fun hold now same₁ => ?_
  replace own := own.keep (hold.less (by region)) same₁ (by region)
  have frame₁ : TxFrame G r (q 10) (storeLE 8 heap₁ (r 2 + 18446744073709551608#64) (q 10)) := by
    refine ⟨code, jumps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  have buffer₁ := buffer.same (heap := storeLE 8 heap₁ (r 2 + 18446744073709551608#64) (q 10))
    (by region)
  have msg : Same (r 10, 4) m (storeLE 8 heap₁ (r 2 + 18446744073709551608#64) (q 10)) := by
    region
  have blank : readLE (storeLE 8 heap₁ (r 2 + 18446744073709551608#64) (q 10)) (q 10) 1 = 0#64 := by
    have none : readLE heap₁ (q 10) 1 = 0#64 := by
      have := zero₁ 0 Nat.one_pos
      rw [show q 10 + BitVec.ofNat 64 0 = q 10 from BitVec.add_zero _] at this
      rw [BtcLean.Impl.Btcd.RiscV.readByte, this]
      rfl
    rv_fact
  by_cases zero : n = 0
  swap
  · rw [ite_eq_right (show n.toBitVec ≠ 0#64 from fun h => zero (UInt64.toBitVec_inj.mp h))]
    have mine := (own.cons now (by region) (by region)
      (new₁.last (now.held _ (by simp))) (by region) live)
    replace now := now.less (w' := txFrame r :: txRanges r) (l' := txFrame r :: txRanges r)
      (n' := []) (by unfold txFrame txRanges; region) (by unfold txFrame txRanges; region)
      (by region) le_rfl le_rfl
    go_run 68
    refine next (q 10) 0#64 n bs _ _ _ (.inl ⟨zero, rfl, rfl, rfl⟩)
      ⟨now, mine, frame₁, buffer₁, small, by omega⟩ held₁.toShown blank msg ?_ ?_ ?_
    all_goals rv_fact
  subst zero
  rw [ite_eq_left (show UInt64.toBitVec 0 = 0#64 from rfl)]
  go_run
  go_keep hold leads_readAtLeast (n := 1) (bs := bs) (cap := 1) rt site.lib.gl tables
    with q₂ heap₂ got
  replace own := own.keep (hold.less (by region)) bytes (by region)
  by_cases enough : 1 ≤ bs.length
  swap
  · rw [FullRead, ite_eq_right enough] at got
    go_run
    rw [ite_eq_right got]
    go_run
    go_return
    refine fail rfl (fun t eq => ?_) _ _ s [] (by simpa only [readPut] using got)
      (site.made own now)
    rw [eq] at enough
    simp at enough
  rw [FullRead, ite_eq_left enough] at got
  obtain ⟨good, buffer₂, text⟩ := got
  obtain ⟨b, tail, rfl⟩ := List.exists_cons_of_length_pos enough
  have value : readLE heap₂ (q 10) 1 = BitVec.ofNat 64 b.toNat := first_byte text
  have mine := (own.cons now (by region) (by region)
    (new₁.last (now.held _ (by simp))) (by region) live)
  have frame₂ : TxFrame G r (q 10) heap₂ := by
    refine ⟨code, jumps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rw [List.drop_one, List.tail_cons] at buffer₂
  rw [List.length_cons] at small budget
  have msg₂ : Same (r 10, 4) m heap₂ := by region
  go_run
  by_cases one : b = 1
  swap
  · rw [ite_eq_right (show 1#64 ≠ BitVec.ofNat 64 b.toNat from fun eq =>
      one (byte_eq (k := 1) eq))]
    replace now := now.less (w' := txFrame r :: txRanges r) (l' := txFrame r :: txRanges r)
      (n' := []) (by unfold txFrame txRanges; region) (by unfold txFrame txRanges; region)
      (by region) le_rfl le_rfl
    refine txError_flag site (rate := 64) (spare := spare) ⟨now, mine, frame₂, buffer₂, ?_, ?_⟩ reserve
      held₁.toShown ?_ ?_ ?_ (fail rfl fun t eq => absurd (List.cons.inj eq).1 one)
    · omega
    · rw [Nat.add_mul, Nat.one_mul] at budget
      omega
    all_goals rv_fact
  subst one
  rw [ite_eq_left (show 1#64 = BitVec.ofNat 64 (UInt8.toNat 1) from rfl)]
  go_run
  go_keep hold leads_readVarInt (bs := tail) rt site.lib.gl site.lib.tables with q₃ heap₃ got
  replace own := own.keep (hold.less (by region)) bytes (by region)
  unfold VarIntOut at got
  rcases found : CompactSize.decode tail with _ | ⟨c, left⟩
  · rw [found] at got
    go_run
    rw [ite_eq_right got]
    go_run
    go_return
    refine fail rfl (fun t eq => ?_) _ _ s [] (by simpa only [readPut] using got)
      (site.made own now)
    rw [← (List.cons.inj eq).2]
    exact found
  rw [found] at got
  obtain ⟨yes, buffer₃, count⟩ := got
  have less := count_takes found
  have paid := Nat.mul_le_mul_right G.fee less
  rw [Nat.succ_mul] at paid
  rw [Nat.add_mul, Nat.one_mul] at budget
  replace mine := (own.cons now (by region) (by region)
    (new₁.last (now.held _ (by simp))) (by region) live)
  have msg₃ : Same (r 10, 4) m heap₃ := by region
  replace now := now.less (w' := txFrame r :: txRanges r) (l' := txFrame r :: txRanges r)
    (n' := []) (by unfold txFrame txRanges; region) (by unfold txFrame txRanges; region)
    (by region) le_rfl le_rfl
  go_run 68
  refine next (q 10) 1#64 c left _ _ _ (.inr ⟨rfl, rfl, tail, rfl, found⟩)
    ⟨now, mine, ⟨code, jumps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, buffer₃, by omega, by omega⟩
    held₁.toShown ?_ msg₃ ?_ ?_ ?_
  all_goals rv_fact
  rfl

end BtcLean.Impl.ISA.RV64.Decode
