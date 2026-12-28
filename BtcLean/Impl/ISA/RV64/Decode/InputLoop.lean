import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.RV64.Decode.OwnRecord
import BtcLean.Impl.ISA.RV64.Decode.RecordLoop
import BtcLean.Impl.ISA.RV64.Decode.RecordTakes
import BtcLean.Impl.ISA.RV64.Decode.TxWindows

/-!
  # The loop over the inputs in btcd's transaction reader

  Checked claims:

  * `leads_inputStep`: one step of the loop reads one input or returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ : Memory}
  {ws old : List (Word × Nat)} {f A P pc : Word} {cost rate spare : Nat}
  {out : (Nat → Word) → Memory → Prop}

/-- An input that the reader has filled. It has no witness yet. -/
def InputMade (G : Program) (a : Word) (m : Memory) (p : Word) (x : TxIn) : Prop :=
  (InputFields a m p x ∧ Zeros m (a + 64#64) 24) ∧
    Shown G.p.readable 1 (p, x.scriptSig.code.val.length)

/-- An input that the reader has not filled yet. -/
def InputBlank (a : Word) (m : Memory) : Prop := Zeros m (a + 64#64) 24

/-- The registers and the variables at the start of a step. X11 has the number of
staged bytes, X9 the index `i` of `c` and X10 the array `A`. -/
structure InputRegs (G : Program) (r : Nat → Word) (A P : Word) (c i total : Nat)
    (u : Nat → Word) (m : Memory) : Prop where
  /-- The frame has the number of inputs. -/
  count : readLE m (r 2 + 18446744073709551368#64) 8 = BitVec.ofNat 64 c
  /-- The function has allocated the whole array before the loop. -/
  made : readLE m (r 2 + 18446744073709551440#64) 8 = 1#64
  /-- The transaction points to the array of pointers. -/
  ins : readLE m (r 10 + 8#64) 8 = P
  /-- The transaction has the number of inputs. -/
  size : readLE m (r 10 + 16#64) 8 = BitVec.ofNat 64 c
  /-- The stack pointer. -/
  u2 : u 2 = r 2 + 18446744073709551136#64
  /-- The number of inputs. -/
  u5 : u 5 = BitVec.ofNat 64 c
  /-- The address of the transaction. -/
  u6 : u 6 = r 10
  /-- The number of inputs. -/
  u7 : u 7 = BitVec.ofNat 64 c
  /-- The number of inputs. -/
  u8 : u 8 = BitVec.ofNat 64 c
  /-- The number of inputs that are finished. -/
  u9 : u 9 = BitVec.ofNat 64 i
  /-- The address of the array of inputs. -/
  u10 : u 10 = A
  /-- The number of bytes in use. -/
  u11 : u 11 = BitVec.ofNat 64 total
  /-- The goroutine. -/
  u27 : u 27 = G.thread

set_option maxRecDepth 65536 in
/-- The loop reads the next input. -/
theorem leads_inputStep (site : TxSite G S pool r start ws old) {c : Nat}
    (rows : Owned G.p.readable G.p.writable 8 (A, 96 * c))
    (cells : Owned G.p.readable G.p.writable 8 (P, 8 * c)) (few : c < 2 ^ 32) (two : 2 ≤ rate)
    (reserve : 8 * G.fee ≤ spare) :
    RecordStep G S r ws old cost rate spare 96 c m₀ f A P (btcdRV64TxDecodeBase + 988#64) pc
      (InputMade G) InputBlank (fun x => x.scriptSig.code.val) (InputRegs G r A P c) out := by
  intro i lt k m s bs u W st zero regs fail next
  unfold InputBlank at zero
  obtain ⟨now, own, frame, buffer, short, budget⟩ := st
  have all := site.lib
  have args := site.args
  have ready := site.ready
  obtain ⟨count, made, ins, size, u2, u5, u6, u7, u8, u9, u10, u11, u27⟩ := regs
  have rt := all.rt
  have barrier := rt.flag
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txInputStep.loaded (code .txDecode)
  obtain ⟨now', own'⟩ := own.take (T := [_, _]) now
  unfold txFrame txRanges at own'
  unfold txFrame txRanges txDepth at now'
  simp only [List.cons_append, List.nil_append] at now' own'
  have row := elem_owned (size := 12) rows lt
  have cell := word_owned cells lt
  dsimp only [Nat.reduceMul] at row
  have parts := own.parts (T := [_, _])
  generalize elem : A + BitVec.ofNat 64 (96 * i) = e at *
  generalize slot : P + BitVec.ofNat 64 (8 * i) = z at *
  unfold txFrame txRanges at parts
  have far₁ := parts.2 _ (.head _)
  have far₂ := parts.2 _ (.tail _ (.head _))
  have apart := (List.pairwise_cons.mp parts.1).1 _ (.head _)
  clear now own
  unfold txRanges txDepth at ready
  rename' now' => now, own' => own
  have own₂ := args.spill
  have own₃ := args.tx
  have own₄ := args.self
  have own₅ := args.buf
  go_rest 480
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  have shift : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have times : 96#64 * BitVec.ofNat 64 i = BitVec.ofNat 64 (96 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [shift, times, elem, slot]
  have hold := own.pool
  go_meet_keep hold 0x2ae722 [18 ↦ z, 14 ↦ e, 6 ↦ r 10] with v heap
  replace own := own.keep hold bytes (by region)
  clear hold
  go_run
  refine leads_own own now (by region) (by region) fun own now rest saved => ?_
  unfold Arena.open Arena.free at now rest
  simp only [List.cons_append, List.nil_append] at now rest
  have call := @leads_readTxIn G S
  unfold inputRanges Arena.free at call
  have kept := bytes
  have away₁ : Away (s.array, 8 * s.room) _ := own.pool.away _ (by simp [Arena.open])
  have away₂ : Away s.free _ := own.pool.away _ (by simp [Arena.open])
  have away₃ : Apart (s.array, 8 * s.room) s.free := by
    have := own.pairs
    unfold Arena.open at this
    exact (List.pairwise_cons.mp this).1 _ (.head _)
  unfold Arena.free at away₂ away₃
  have paid : scriptCost G s ≤ k := by
    unfold scriptCost
    omega
  have prior := now
  replace now := prior
  have within : s.used + bs.length ≤ arenaLimit := by
    unfold arenaLimit
    omega
  go_keep rest call rt all.msg all.lib all.gl all.tables all.names all.pools all.pg (s := s)
    (bs := bs) with q heap₂ got
  · exact own.at_
  · exact buffer.same (by region)
  go_run 312
  unfold RecordOut at got
  have record {t : Arena} {p : Word} {n : Nat} := ArenaOwn.record (t := t) (p := p) (n := n)
    (ks := txFrame r :: txRanges r) (T := [(e, 96), (z, 8)]) own parts prior now
  rcases found : Codec.decode (α := TxIn) bs with _ | ⟨x, tail⟩
  · rw [found] at got
    obtain ⟨no, t, p, n, step, fresh⟩ := got
    obtain ⟨now', own', -⟩ := record step fresh rest bytes paid
    rw [ite_eq_right no]
    go_run
    go_return
    exact fail found _ _ t _ (by simpa only [readPut] using no) (site.made own' now')
  · rw [found] at got
    obtain ⟨yes, buffer', t, p, step, fresh, fields⟩ := got
    obtain ⟨now', own', inside, bytes'⟩ := record step fresh rest bytes paid
    have takes := input_takes found
    have used := step.used
    have len := fields.len
    replace next := next x tail heap₂ t p
    dsimp only at used bytes'
    generalize size : x.scriptSig.code.val.length = l at *
    rw [ite_eq_left yes]
    go_run 28
    refine next _ _ found ⟨now', own', whole.same code jumps (by region)
      (by region) (by region), buffer', by omega, ?_⟩ ⟨⟨fields, ?_⟩, size ▸ step.own.toShown⟩ ?_ ?_
      inside bytes' used
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [used]
      exact (budget_step (d := climb G t.size) (n := l) (new := tail.length) (old := bs.length)
        two (by omega) budget).2
    · exact zeros_same zero (by region)
    · rv_fact
    · refine List.forall_mem_cons.mpr ⟨by region, fun q mem => ?_⟩
      exact fun x hit => (bytes q mem x hit).trans ((saved q mem x hit).trans
        (kept q (List.mem_append_right _ mem) x hit))
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
      rw [BitVec.ofNat_add]
    · rv_fact
    · simp only [readPut]
      rw [used, BitVec.add_comm, ← BitVec.ofNat_add]
    · rv_fact

end BtcLean.Impl.ISA.RV64.Decode
