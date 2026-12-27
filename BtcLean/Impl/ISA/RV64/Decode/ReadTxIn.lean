import BtcLean.Impl.ISA.RV64.Decode.BytesPart
import BtcLean.Impl.ISA.RV64.Decode.FieldNames
import BtcLean.Impl.ISA.RV64.Decode.InputFields
import BtcLean.Impl.ISA.RV64.Decode.ReadOutPoint
import BtcLean.Impl.ISA.RV64.Decode.ReadScript
import BtcLean.Impl.ISA.RV64.Decode.RecordOut
import BtcLean.Impl.ISA.RV64.Decode.StepPool
import BtcLean.Impl.ISA.RV64.Parse.InputLayout

/-!
  # The function readTxInBuf of btcd on RV64

  The function reads an outpoint, a signature script and a sequence number. It does
  not write the witness of the input.

  Checked claims:

  * `leads_readTxIn`: the function fills the structure with the decoded input, or it
    returns an error if the decoder in Lean refuses the bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {pool : Nat → Word}

/-- The ranges that the function writes. -/
def inputRanges (r : Nat → Word) (s : Arena) : List (Word × Nat) :=
  [(r 2 + 8#64, 64), (r 11, 40), (r 15, 8), (r 8, 72), (s.array, 8 * s.room), s.free,
    (r 14, 64), (r 14 + 88#64, 4)]

set_option maxRecDepth 65536 in
/-- X11 has the reader, X14 the input, X15 a scratch buffer and X8 the script
buffer. -/
theorem leads_readTxIn (rt : Runtime G) (msg : MessageLibrary G) (lib : DecodeLibrary G)
    (gl : ReadGlobals G S) (tables : DecodeTables G S) (names : FieldNames G S)
    (pools : ScriptPools G pool) (pg : PoolGlobals G S pool)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdDecodeRV64.image m)
    {s : Arena} {bs : List UInt8}
    (ready : Ready G S r m (inputRanges r s) [] (G.deep + 48 + 64 + 152 + 176 + 80)
      (scriptCost G s)) (arena : ArenaAt G m (r 8) s)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 64))
    (self : Owned G.p.readable G.p.writable 8 (r 11, 40))
    (dest : Owned G.p.readable G.p.writable 1 (r 15, 8))
    (input : Owned G.p.readable G.p.writable 8 (r 14, 96)) (table : r 10 = bufferReaderTable)
    (len : r 16 = 8#64) (space : r 17 = 8#64) (buffer : BufferAt G S m (r 11) bs)
    (small : bs.length ≤ 4000000) (most : s.used + bs.length ≤ arenaLimit) :
    Leads G.p G.lib ⟨btcdRV64ReadTxInBase, r, m⟩
      (Returned G ⟨btcdRV64ReadTxInBase, r, m⟩ (inputRanges r s) (scriptCost G s)
        (RecordOut G S m (r 11) (r 8) s (fun x : TxIn => x.scriptSig.code.val)
          (InputFields (r 14)) (Codec.decode bs))) := by
  have script := @leads_readScript G S
  unfold scriptRanges Arena.free at script
  have barrier := rt.flag
  unfold inputRanges Arena.free at ready
  go_start 80
  go_run
  go_call leads_readOutPoint (bs := bs) rt gl tables with q heap got
  · exact buffer.same (by region)
  go_run
  by_cases enough : 36 ≤ bs.length
  · rw [ite_eq_left enough] at got
    rw [ite_eq_left got.1]
    obtain ⟨-, buffer', point⟩ := got
    go_run
    have prior := now
    replace now := prior
    go_call script rt msg lib gl tables pools pg (s := s) (bs := bs.drop 36) (n := 34)
      with q₂ heap₂ got₂
    · exact arena.same (by region) (by region)
    · exact names.input
    · exact names.input_shown
    · rw [List.length_drop]
      omega
    · rw [List.length_drop]
      omega
    have whole : (bs.take 36).length = 36 := by rw [List.length_take]; omega
    have point₂ := point.same (heap := heap₂) whole (by region)
    obtain ⟨t, p, n, step, fresh, same⟩ := got₂.step
    have hold := step.hold fresh prior now (ks := [(r 2 + 18446744073709551536#64, 80),
      (r 2 + 8#64, 64), (r 11, 40), (r 15, 8), (r 8, 72), (r 14, 64), (r 14 + 88#64, 4)])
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
        (r 15, 8), (r 8, 72), (r 14, 64), (r 14 + 88#64, 4)])
        (l' := [(r 2 + 18446744073709551536#64, 80), (r 2 + 8#64, 64), (r 11, 40),
        (r 15, 8), (r 8, 72), (r 14, 64), (r 14 + 88#64, 4)]) (n' := []) (by region) (by region)
        (by region) le_rfl le_rfl
    go_run
    go_meet_keep hold 0x2ad9d0 [5 ↦ r 14, 10, 13] with q₃ heap₃
    clear before
    have point₃ := point₂.same (heap := heap₃) whole (by region)
    go_run
    obtain found | ⟨⟨xs, rest⟩, found⟩ :=
      Option.eq_none_or_eq_some (Parse.readBytes (bs.drop 36))
    · rw [found] at got₂
      rw [ite_eq_right got₂.1]
      rw [Parse.input_none (bs := bs) (.inr (.inl found)) (small.trans (by decide))]
      go_run
      go_return
      obtain ⟨step', fresh'⟩ := step.finish fresh now live hold bytes
        (final := storeLE 8 heap₃ (r 14 + 40#64) (q₂ 10)) (cost' := 8 * G.fee) (by region)
        (by region) (by region) (by unfold scriptCost; dsimp only; omega)
      exact ⟨by simp only [readPut]; exact got₂.1, t, p, n, step', fresh'⟩
    · rw [found] at got₂
      obtain ⟨good, size, cap, buffer'', text, -⟩ := got₂
      obtain ⟨rfl, rfl⟩ := same _ _ found
      rw [ite_eq_left good]
      go_run
      have kept := bytes
      have own := now
      go_keep hold leads_readAtLeast (n := 4) (bs := rest) (cap := 8) rt gl tables code
        with q₄ heap₄ got₄
      · exact buffer''.same (by region)
      have both : ∀ q ∈ stepRanges s t (q₂ 10) xs.length, Same q heap₂ heap₄ :=
        fun q mem x hit => (bytes q mem x hit).trans (kept q mem x hit)
      by_cases more : 4 ≤ rest.length
      · rw [FullRead, ite_eq_left more] at got₄
        obtain ⟨good', buffer₄, last⟩ := got₄
        go_run
        rw [four_join]
        go_return
        obtain ⟨x, decoded, txid, script', vout, sequence⟩ :=
          Parse.input_some (bs := bs) (by omega) found more
        rw [decoded]
        have point₄ := point₃.same (heap := heap₄) whole (by region)
        have text₄ := text.same (heap := heap₄) rfl (both _ (by simp [stepRanges]))
        have away := hold.away (q₂ 10, xs.length) (by simp [stepRanges])
        obtain ⟨step', fresh'⟩ := step.finish fresh now live hold both
          (final := storeLE 4 heap₄ (r 14 + 88#64) (readLE heap₄ (r 15) 4))
          (cost' := 8 * G.fee) (by region) (by region) (by region)
          (by unfold scriptCost; dsimp only; omega)
        rw [← script'] at step' fresh' text₄ away size cap
        have end_ := point₄.same (heap := storeLE 4 heap₄ (r 14 + 88#64) (readLE heap₄ (r 15) 4))
          whole (by region)
        have index : Chain.Spells (r 14 + 32#64) ((bs.drop 32).take 4)
            (storeLE 4 heap₄ (r 14 + 88#64) (readLE heap₄ (r 15) 4)) := by
          have := bytes_drop end_ 32
          rwa [List.drop_take] at this
        refine ⟨by rv_fact, buffer₄.same (by region), t, q₂ 10, step', fresh', ?_, ?_, ?_, ?_, ?_,
          ?_, ?_⟩
        · have := bytes_take end_ 32
          rwa [List.take_take, show min 32 36 = 32 from rfl, ← txid] at this
        · exact (vout _ _ index).trans (field_word _)
        · rv_fact
        · rv_fact
        · rv_fact
        · exact text₄.same rfl (by region)
        · exact (sequence _ _ (bytes_four more last)).trans (field_word _)
      · rw [FullRead, ite_eq_right more] at got₄
        go_run
        rw [ite_eq_right got₄]
        rw [Parse.input_none (bs := bs) (.inr (.inr ⟨xs, rest, found, by omega⟩))
          (small.trans (by decide))]
        go_run
        go_return
        obtain ⟨step', fresh'⟩ := step.finish fresh now live hold both (final := heap₄)
          (cost' := 8 * G.fee) (by region) (by region) (by region)
          (by unfold scriptCost; dsimp only; omega)
        exact ⟨by simp only [readPut]; exact got₄, _, _, _, step', fresh'⟩
  · rw [ite_eq_right enough] at got
    rw [ite_eq_right got]
    have none := Parse.input_none (bs := bs) (.inl (by omega)) (small.trans (by decide))
    rw [none]
    go_run
    go_return
    have paid := now.room
    dsimp only [scriptCost] at paid
    exact ⟨got, s, 0#64, 0, .none (arena.same (by region) (by region)) (by omega), fresh_none _⟩

end BtcLean.Impl.ISA.RV64.Decode
