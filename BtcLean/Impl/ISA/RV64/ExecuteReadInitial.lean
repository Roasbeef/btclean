import BtcLean.Impl.ISA.RV64.ExecuteReadLayout

/-!
  # The first RV64 Step input after successful parsing

  An empty scriptSig selects scriptPubKey. Otherwise execution
  starts with scriptSig. The public wrapper and loop save their
  caller words without touching the embedded tokenizer.

  Checked claims:
  * The first Step sees cursor zero and ordinal minus one on the
    selected script, and both engine counters are zero.
  * The original script capacity and live table view persist.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp vm g data : Word} {r : Nat → Word} {m out : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {heap : Memory}
  {old pair script len capacity main alt ra : Word}
  {respond : State → Option State}

variable {sigCap : Word}

/-- The initialized opcode position and operation count are zero
for either choice of the starting script. -/
theorem initialCounters (h : Success p live old vm pair m r script len sigCap main alt s) :
    readLE s.mem (vm + 160) 8 = 0 ∧ readLE s.mem (vm + 376) 8 = 0 := by
  have data := returnedFrame h
  simp (disch := decide) only [data.bytes.read, completed, txCopy, List.foldl_cons,
    List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores,
    scriptsModel, DisjointRead.read_field]
  unfold assigned
  split <;> simp (disch := decide) only [fields, DisjointRead.read_field]
  all_goals simp [readLE]

/-- The selected tokenizer is still fresh on entry to Step. -/
theorem freshAtStep (h : Success p live old vm pair m r script len sigCap main alt s)
    (clear : DisjointRead sp 296 vm 440)
    (ptr : (if len = 0 then r 10 else script) = data)
    (size : (if len = 0 then r 11 else len) = word bytes.length)
    (space : (if len = 0 then r 12 else sigCap) = capacity) (ra : Word) :
    Scan.Fresh (saved s.mem sp vm ra) (vm + 176) data
      (word bytes.length) (word capacity.toNat) := by
  have frame := saved_framed s.mem sp vm ra
  have keep (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440) :
      readLE (saved s.mem sp vm ra) (vm + off) n = readLE s.mem (vm + off) n :=
    frame _ _ (by simpa using clear.field off.toNat n fits)
  have initial := h.fresh
  rw [ptr, size, space] at initial
  rw [show word capacity.toNat = capacity by simp [word]]
  simp (disch := decide) only [Scan.Fresh, BitVec.add_assoc, keep]
  simpa only [Scan.Fresh, BitVec.add_assoc] using initial

/-- The script and its original capacity, initialized tables and
disabled write barrier are available at the first Step call. -/
theorem firstInput (h : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (layout : ReadLayout p (base old) vm (r 27) data bytes)
    (ptr : (if len = 0 then r 10 else script) = data)
    (size : (if len = 0 then r 11 else len) = word bytes.length)
    (space : (if len = 0 then r 12 else sigCap) = capacity) (ra : Word) :
    let heap := saved s.mem (base old) vm ra
    Input heap (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes 0 capacity.toNat ∧
    (readLE heap (vm + 208) 4).truncate 32 = BitVec.ofNat 32 0 - 1 ∧
    readLE heap (vm + 256) 8 = 0 := by
  have keep := (returnedFrame h).kept
  have fresh := freshAtStep h layout.apart ptr size space ra
  have frame := saved_framed s.mem (base old) vm ra
  have input := fresh.input frame layout.tables layout.flag (env.after keep).disabled
    (fun i hi => (keep.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi))
    (image.afterTables ctx.outside keep)
  obtain ⟨_, _, _, _, prev, _, nil⟩ := fresh
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at prev nil
  exact ⟨input, prev, nil⟩

end BtcLean.Impl.ISA.RV64.Execute
