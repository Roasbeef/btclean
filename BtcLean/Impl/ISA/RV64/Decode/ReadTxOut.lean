import BtcLean.Impl.ISA.RV64.Decode.FieldNames
import BtcLean.Impl.ISA.RV64.Decode.OutputFields
import BtcLean.Impl.ISA.RV64.Decode.ReadScript
import BtcLean.Impl.ISA.RV64.Decode.RecordOut
import BtcLean.Impl.ISA.RV64.Decode.StepPool
import BtcLean.Impl.ISA.RV64.Parse.OutputLayout

/-!
  # The function readTxOutBuf of btcd on RV64

  The function reads a value and a public key script.

  Checked claims:

  * `leads_readTxOut`: the function fills the structure with the decoded output, or
    it returns an error if the decoder in Lean refuses the bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {pool : Nat → Word}

/-- The ranges that the function writes. -/
def outputRanges (r : Nat → Word) (s : Arena) : List (Word × Nat) :=
  [(r 2 + 8#64, 64), (r 11, 40), (r 15, 8), (r 8, 72), (s.array, 8 * s.room), s.free,
    (r 14, 32)]

set_option maxRecDepth 65536 in
/-- X11 has the reader, X14 the output, X15 a scratch buffer and X8 the script
buffer. -/
theorem leads_readTxOut (rt : Runtime G) (msg : MessageLibrary G) (lib : DecodeLibrary G)
    (gl : ReadGlobals G S) (tables : DecodeTables G S) (names : FieldNames G S)
    (pools : ScriptPools G pool) (pg : PoolGlobals G S pool)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdDecodeRV64.image m)
    {s : Arena} {bs : List UInt8}
    (ready : Ready G S r m (outputRanges r s) [] (G.deep + 48 + 64 + 152 + 176 + 80)
      (scriptCost G s)) (arena : ArenaAt G m (r 8) s)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 64))
    (self : Owned G.p.readable G.p.writable 8 (r 11, 40))
    (dest : Owned G.p.readable G.p.writable 1 (r 15, 8))
    (output : Owned G.p.readable G.p.writable 8 (r 14, 32)) (table : r 10 = bufferReaderTable)
    (len : r 16 = 8#64) (space : r 17 = 8#64) (buffer : BufferAt G S m (r 11) bs)
    (small : bs.length ≤ 4000000) (most : s.used + bs.length ≤ arenaLimit) :
    Leads G.p G.lib ⟨btcdRV64ReadTxOutBase, r, m⟩
      (Returned G ⟨btcdRV64ReadTxOutBase, r, m⟩ (outputRanges r s) (scriptCost G s)
        (RecordOut G S m (r 11) (r 8) s (fun x : TxOut => x.scriptPubKey.code.val)
          (OutputFields (r 14)) (Codec.decode bs))) := by
  have script := @leads_readScript G S
  unfold scriptRanges Arena.free at script
  have barrier := rt.flag
  unfold outputRanges Arena.free at ready
  go_start 80
  go_run
  go_call leads_readAtLeast (n := 8) (bs := bs) (cap := 8) rt gl tables with q heap got
  · exact buffer.same (by region)
  by_cases enough : 8 ≤ bs.length
  · rw [FullRead, ite_eq_left enough] at got
    obtain ⟨good, buffer', value⟩ := got
    go_run
    simp only [eight_bytes] at *
    have prior := now.stores (m' := storeLE 8 heap (r 14) (readLE heap (r 15) 8)) (by region)
    replace now := now
    go_call script rt msg lib gl tables pools pg (s := s) (bs := bs.drop 8) (n := 36)
      with q₂ heap₂ got₂
    · exact arena.same (by region) (by region)
    · exact names.output
    · exact names.output_shown
    · exact buffer'.same (by region)
    · rw [List.length_drop]
      omega
    · rw [List.length_drop]
      omega
    have field : readLE heap₂ (r 14) 8 = readLE heap (r 15) 8 := by rv_fact
    obtain ⟨t, p, n, step, fresh, same⟩ := got₂.step
    have hold := step.hold fresh prior now (ks := [(r 2 + 18446744073709551536#64, 80),
      (r 2 + 8#64, 64), (r 11, 40), (r 15, 8), (r 8, 72), (r 14, 32)])
      (by unfold Arena.free; region) (by unfold Arena.free; region)
      (by unfold Arena.free; region) (by unfold Arena.free; region) (by region) (by region)
      (by unfold Arena.free; region)
    have before := prior.room
    have paid := step.room
    have live := prior.live
    dsimp only at before live
    clear prior
    replace now := (now.credit (k' := climb G t.size) (by
      unfold scriptCost at *
      dsimp only
      omega)).less (w' := [(r 2 + 18446744073709551536#64, 80), (r 2 + 8#64, 64), (r 11, 40),
        (r 15, 8), (r 8, 72), (r 14, 32)])
        (l' := [(r 2 + 18446744073709551536#64, 80), (r 2 + 8#64, 64), (r 11, 40),
        (r 15, 8), (r 8, 72), (r 14, 32)]) (n' := []) (by region) (by region)
        (by region) le_rfl le_rfl
    go_run
    go_meet_keep hold 0x2afff6 [5 ↦ r 14, 10, 13] with q₃ heap₃
    clear before
    go_run
    go_return
    obtain ⟨step', fresh'⟩ := step.finish fresh now live hold bytes
      (final := storeLE 8 heap₃ (r 14 + 8#64) (q₂ 10)) (cost' := 8 * G.fee) (by region)
      (by region) (by region) (by unfold scriptCost; dsimp only; omega)
    obtain ⟨no, yes⟩ := Parse.output_rest (bs := bs) enough value (small.trans (by decide))
    obtain found | ⟨⟨xs, rest⟩, found⟩ :=
      Option.eq_none_or_eq_some (Parse.readBytes (bs.drop 8))
    · rw [found] at got₂
      rw [no found]
      exact ⟨by simp only [readPut]; exact got₂.1, t, p, n, step', fresh'⟩
    · rw [found] at got₂
      obtain ⟨good, size, cap, buffer'', text, -⟩ := got₂
      obtain ⟨rfl, rfl⟩ := same _ _ found
      obtain ⟨x, decoded, number, script'⟩ := yes _ _ found
      rw [decoded]
      have text₃ := text.same (heap := heap₃) rfl (bytes _ (by simp [stepRanges]))
      have away := hold.away (q₂ 10, xs.length) (by simp [stepRanges])
      rw [← script'] at step' fresh' text₃ away size cap
      refine ⟨by rv_fact, buffer''.same (by region), t, q₂ 10, step', fresh', ?_, ?_, ?_, ?_, ?_⟩
      · have wide : x.value.toBitVec = BitVec.ofNat 64 x.value.toNat := by simp
        rw [← wide, ← number]
        rv_fact
      · rv_fact
      · rv_fact
      · rv_fact
      · exact text₃.same rfl (by region)
  · rw [FullRead, ite_eq_right enough] at got
    go_run
    rw [ite_eq_right got]
    rw [Parse.output_short (by omega)]
    go_run
    go_return
    have paid := now.room
    dsimp only [scriptCost] at paid
    exact ⟨got, s, 0#64, 0, .none (arena.same (by region) (by region)) (by omega), fresh_none _⟩

end BtcLean.Impl.ISA.RV64.Decode
