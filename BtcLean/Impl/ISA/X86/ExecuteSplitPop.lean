import BtcLean.Impl.ISA.X86.ExecuteSplitCond

/-!
  # Popping the locking payload on x86-64

  Checked claims:
  * With two items and the clean-stack check disabled, the condition
    call removes slot one and scans its original bytes.
  * PopBool returns the Bitcoin Script truth value and depth one.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

variable {sig : List UInt8} {first second : Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

/-- The pop reads the top item, independently of the original
unlocking script length saved at construction. -/
theorem PushCondition.removeLength {sigSize : Word} (bound : d < 1000)
    (req : PushCondition live m old fs vm main bp ra (r 14) buf len capacity d t)
    (h : Success p live old fs vm pair m r script sigSize sigCap main alt s)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (clear : Clear old vm 440)
    (item : DisjointRead (StackPush.slot main d) 24 (child old) 440) (free : StackClear live old) :
    CheckedArrives p t (RemovedAt live m t.mem old fs vm bp ra (r 14) buf len capacity d) := by
  obtain ⟨initial, a, path, pop⟩ :=
    req.toPop bound env images ctx (returnedFrame h).engine clear free
  obtain ⟨_, _, _, _, _, _, _, _, _, outer, data⟩ := req
  obtain ⟨_, b, run, call⟩ := pop.toNip env images ctx free data.kept
  obtain ⟨_, u, tail, _, last, result⟩ :=
    call.removeAtLength outer data.header data.item data.kept bound h env images ctx clear item free
  exact ⟨initial, u, path.trans (run.trans (tail.tail last)), result⟩


/-- The final condition test scans the top slot's original bytes.
The source slice can belong to either script. -/
theorem PushCondition.scanTop {source sourceCap : Word} {sourceBytes : List UInt8}
    (cond : PushCondition live m old fs vm main (r 5) ra (r 14)
      (sliceBase source 0 sourceCap.toNat second.opcode) (word second.data.length)
      (sliceCapacity 0 sourceCap.toNat second.opcode) 1 t)
    (item : PushItem p out main source sourceBytes.length 0 sourceCap.toNat 1 second)
    (prior : Preserved live old 296 m out)
    (src : ParseInput p live m old (r 14) source sourceCap sourceBytes)
    (h : Success p live old fs vm pair m r script (word sig.length) sigCap main alt s)
    (env : Setup p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (checks : CheckImages p live old m)
    (pos : 0 < second.data.length) (size : second.data.length ≤ 520) :
    CheckedArrives p t (ObservedAt live m old fs vm (r 5) ra (r 14)
      (if Script.castToBool second.data then 1 else 0) 1) := by
  have support := frameAccess image ctx
  have slot := outside.storeField 24 24 (by decide)
  obtain ⟨initial, a, pop, removed⟩ :=
    cond.removeLength (by decide) h env checks support clear slot free
  have kept : Preserved live old 296 m a.mem := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, keep⟩ := removed
    exact keep
  have contents (j : Nat) (hj : j < second.data.length) :
      a.mem (sliceBase source 0 sourceCap.toNat second.opcode + word j) =
        second.data[j].toBitVec := by
    obtain ⟨_, ptr, fits⟩ := item.source pos
    have span := src.backing.field _ second.data.length fits
    have gap := src.outside.1.field _ second.data.length fits
    have value := item.contents j hj
    rw [ptr] at value ⊢
    exact (kept.byte span gap hj).trans ((prior.byte span gap hj).symm.trans value)
  obtain ⟨_, z, scan, _, ret, result⟩ :=
    removed.payload env checks support (item.readable pos) size contents
  exact ⟨initial, z, pop.trans (scan.tail ret), result⟩

/-- The top slice comes from the locking script. Its complete byte
scan gives the Script Boolean cast, including negative zero. -/
theorem SplitStack.observed
    (done : SplitStack p live m old vm main (r 5) ra script sigCap (r 0) (r 1)
      sig pk first second t u w)
    (thread : t.regs 14 = r 14) (tls : t.fsBase = fs)
    (h : Success p live old fs vm pair m r script (word sig.length) sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (regions : DropLive live protect old vm (StackPush.slot main 1))
    (runtime : Runtime p respond protect t) (bound : pk.length ≤ 10000)
    (pos : 0 < second.data.length) (size : second.data.length ≤ 520) :
    ∃ v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 t v ∧
      ObservedAt live m old fs vm (r 5) ra (r 14)
        (if Script.castToBool second.data then 1 else 0) 1 v := by
  obtain ⟨v, via, cond⟩ := done.condition thread tls h env images image ctx clear free outside
    drop regions runtime bound
  obtain ⟨_, z, scan, result⟩ :=
    cond.scanTop done.post.item done.post.kept ctx h env image ctx clear free outside
      checks pos size
  exact ⟨z, via.append scan, result⟩

end BtcLean.Impl.ISA.X86.Execute
