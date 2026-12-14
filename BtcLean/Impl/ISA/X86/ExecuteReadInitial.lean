import BtcLean.Impl.ISA.X86.ExecuteReadOpcode
import BtcLean.Impl.ISA.X86.ExecuteInvoke
import BtcLean.Impl.ISA.X86.EngineParseInput

/-!
  # The first x86-64 Step input after construction

  The first script is scriptSig unless it is empty. In either case
  its original backing and capacity are available, and the previous
  constructor and parser frames supply the whole Step frame.

  Checked claims:
  * The parser and constructor resources suffice for every successful
    token width, including the extra spills made by Next.
  * Both engine counters start at zero, and the embedded tokenizer
    sees the selected script at byte zero with ordinal minus one.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t : State}

open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (txCopy tokenizer tokenFields stackStores assigned)

/-- The shared parser and constructor layout provides the full
Step frame and protects the original script and tables. -/
theorem StepAccess.ofParseInput (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old g) (ctx : ParseInput p live m old g data capacity bytes)
    (engine : Allocated p live old vm 440) (free : StackClear live old)
    (clear : Clear old vm 440) : StepAccess p (child old) vm g data bytes := by
  have tables : OutsideTables vm 440 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase :=
    ⟨engine.apart ctx.backing, engine.apart image.pointer,
      engine.apart image.records, engine.apart image.hits⟩
  exact ⟨images.method.2.1, image.next.2.1, region ctx.access.layout.read env.read,
    region ctx.access.layout.write env.write, engine.1.2.1,
    (show UserSpan p.writable vm 440 from engine.2.1).field 176 88 (by decide),
    separate clear, ctx.access.guard, separate (free _ _ image.guard image.apart),
    ctx.access.lookup,
    ⟨separate (free _ _ ctx.backing ctx.outside.1),
      separate (free _ _ image.pointer ctx.outside.2.1),
      separate (free _ _ image.records ctx.outside.2.2.1),
      separate (free _ _ image.hits ctx.outside.2.2.2)⟩,
    tables.field 176 88 (by decide), env.flag, separate (free _ _ env.protectedFlag env.separate),
    (engine.apart env.protectedFlag).storeField 176 88 (by decide)⟩

/-- A returned engine has opcode index and operation count zero
for either choice of initial script. -/
theorem initialCounters (h : Success p live old fs vm pair m r script len sigCap main alt s) :
    readLE s.mem (vm + 160) 8 = 0 ∧ readLE s.mem (vm + 376) 8 = 0 := by
  have obj := returnedFrame h
  simp (disch := decide) only [obj.bytes.read, completed, txCopy, List.foldl_cons,
    List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel, mainModel,
    stackStores, scriptsModel, DisjointRead.read_field]
  unfold assigned
  split <;> simp (disch := decide) only [NewEngine.fields, DisjointRead.read_field]
  all_goals simp [readLE]

/-- The wrapper and loop preserve the fresh tokenizer at byte zero,
the original slice and tables, and both words of the nil error. -/
theorem firstInput (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (access : StepAccess p (child old) vm (r 14) data bytes)
    (ptr : (if len = 0 then r 0 else script) = data)
    (size : (if len = 0 then r 3 else len) = word bytes.length)
    (space : (if len = 0 then r 1 else sigCap) = capacity) (ra : Word) :
    let heap := saved (incoming s.mem (child old) ra) (child old) vm (r 5)
    Input heap (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes 0 capacity.toNat ∧
    (readLE heap (vm + 208) 4).truncate 32 = (0 : Word).truncate 32 - 1 ∧
    readLE heap (vm + 256) 8 = 0 := by
  let heap := saved (incoming s.mem (child old) ra) (child old) vm (r 5)
  have frame := beforeStep_framed s.mem (child old) vm (r 5) ra
  have same (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440) :
      readLE heap (vm + off) n = readLE s.mem (vm + off) n :=
    frame _ _ (by simpa using access.apart.field off.toNat n fits)
  have fresh : Scan.Fresh heap (vm + 176) data (word bytes.length) (word capacity.toNat) := by
    have initial := h.fresh
    rw [ptr, size, space] at initial
    rw [show word capacity.toNat = capacity by simp [word]]
    simp (disch := decide) only [Scan.Fresh, BitVec.add_assoc, same]
    simpa only [Scan.Fresh, BitVec.add_assoc] using initial
  have keep := (returnedFrame h).kept
  have input := fresh.input frame access.tables access.stackFlag (env.after keep).disabled
    (fun i hi => (keep.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi))
    (image.afterTables ctx.outside keep)
  obtain ⟨_, _, _, _, prev, _, nil⟩ := fresh
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at prev nil
  exact ⟨input, prev, nil⟩

end BtcLean.Impl.ISA.X86.Execute
