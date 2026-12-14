import BtcLean.Impl.ISA.RV64.ExecutePushFirst
import BtcLean.Impl.ISA.RV64.ExecuteNopAdvance

/-!
  # The first RV64 payload preserves the plain script state

  Step saves its engine pointer before obtaining a token. The
  tokenizer spills, dispatcher spills and stack stores leave the
  outer caller links and original script bytes intact.

  Checked claims:
  * The first payload establishes the singleton invariant with its
    exact slice header, nil tokenizer error and live caller slots.
  * The script index is one. The alternate and condition stacks
    remain empty after dispatchOpcode and executeOpcode return.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes : List UInt8} {i n : Nat}

variable {buf len capacity : Word} {token : Script.Token} {pk rest : List UInt8}
  {step u : State}

private theorem savedAfterPush
    (done : AfterPush heap (dispatchBase old) vm main g data 0 1003 0 n token t)
    (post : PushPost t.mem (base old) vm data pk 0 n 0 0 token)
    (calls : SavedCalls heap (base old) vm ra)
    (clear : Clear old vm 440) (item : Clear old main 24) :
    SavedCalls t.mem (base old) vm ra := by
  obtain ⟨_, _, _, _, _, mem, _⟩ := done
  have keep (off : Word) (used : off = 256 ∨ off = 280 ∨ off = 288) :
      readLE t.mem (base old + off) 8 = readLE heap (base old + off) 8 := by
    have fits : off.toNat + 8 ≤ 296 := by rcases used with rfl | rfl | rfl <;> decide
    have spill : DisjointRead (dispatchBase old) 208 (base old + off) 8 := by
      rw [← pushTop, BitVec.add_assoc]
      suffices DisjointRead (dispatchBase old + 0) 208
          (dispatchBase old + (176 + off)) 8 by simpa using this
      apply DisjointRead.atOffsets
      rcases used with rfl | rfl | rfl <;> decide
    have miss := ((separate clear).1.flip.storeField 296 8 (by decide)).field off.toNat 8 fits
    have slot := (separate item).1.flip.field off.toNat 8 fits
    rw [mem]
    exact afterPayload_read spill (by simpa using miss)
      (by simpa [StackPush.slot, word] using slot) _ _ _ _
  obtain ⟨_, _, _, _, _, link, recv, _⟩ := post
  exact ⟨link, (keep 256 (by decide)).trans calls.2.1, recv,
    (keep 280 (by decide)).trans calls.2.2.2.1, (keep 288 (by decide)).trans calls.2.2.2.2⟩

/-- A successful first data push with an empty scriptSig establishes
the singleton stack invariant, including the saved callers, and
leaves the tokenizer's error type nil. -/
theorem AfterPush.singleton
    (done : AfterPush heap (dispatchBase old) vm main g data 0 1003 0 n token t)
    (post : PushPost t.mem (base old) vm data pk 0 n 0 0 token)
    (read : ReadPost step.mem heap (base old) vm data pk 0 n 0 0 token rest)
    (entry : AtStep s.mem (base old) vm ra g step)
    (calls : SavedCalls heap (base old) vm ra) (kept : Preserved live old 296 m heap)
    (success : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (item : Clear old main 24) (free : StackClear live old)
    (frame : DispatchStack p live old vm main) :
    SingletonData live m old vm main ra (sliceBase data 0 n token.opcode)
      (word token.data.length) (sliceCapacity 0 n token.opcode) t.mem ∧
    readLE t.mem (vm + 248) 8 = 0 := by
  have saved := savedAfterPush done post calls clear item
  obtain ⟨_, _, _, _, _, mem, head, elem, _⟩ := done
  obtain ⟨_, input, _, _, _, _, _, _, _, _, effects⟩ := read
  have values := returnedFrame success
  have items := success.2.2.2.2.2.2.2.1
  have engine (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440)
      (sep : ∀ j : Fin k, 8 ≤ (off + word j.val - 296).toNat) :
      readLE t.mem (vm + off) k = readLE heap (vm + off) k := by
    rw [mem]
    have gap := (pushApart frame.engine clear).field off.toNat k fits
    exact afterPayload_read (by simpa using gap) (DisjointRead.atOffsets vm sep)
      (by simpa [StackPush.slot, word] using (itemEngine success).field off.toNat k fits) _ _ _ _
  have field (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440)
      (depth : ∀ j : Fin k, 8 ≤ (off + word j.val - 296).toNat)
      (tokenizer : ∀ j : Fin k, 88 ≤ (off + word j.val - 176).toNat) :
      readLE t.mem (vm + off) k = readLE (completed m vm pair script 0 cap r main alt)
        (vm + off) k := by
    obtain ⟨stack, link⟩ := separate (clear.field fits)
    rw [engine off k fits depth, effects.keep stack link (DisjointRead.atOffsets vm tokenizer),
      entry.2.2.2.2.2, saved_framed _ _ _ _ _ _ stack]
    exact values.bytes.read off k fits
  have keep : Preserved live old 296 m t.mem := by
    intro a k alive away
    have spill := pushApart (frame.outside a k alive away) (free a k alive away)
    have depth := (values.engine.apart alive).storeField 296 8 (by decide)
    have slot := itemApart items alive
    rw [mem]
    exact (afterPayload_read spill depth (by simpa [StackPush.slot, word] using slot)
      _ _ _ _).trans (kept a k alive away)
  have nil : readLE t.mem (vm + 248) 8 = 0 := by
    rw [engine _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using input.2.2.1.clear
  refine ⟨⟨saved, ?_, head, by simpa [StackPush.slot, word] using elem,
    ?_, ?_, ?_, keep⟩, nil⟩
  all_goals
    simp (disch := decide) only [Plain, field, completed, txCopy, List.foldl_cons,
      List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores,
      scriptsModel, assigned, ite_true, eq_self, fields, DisjointRead.read_field,
      BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, Scan.read_eight]
    try simp [readLE]

end BtcLean.Impl.ISA.RV64.Execute
