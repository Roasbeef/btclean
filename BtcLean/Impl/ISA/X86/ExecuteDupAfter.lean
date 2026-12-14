import BtcLean.Impl.ISA.X86.ExecuteDupEffects

/-!
  # Live state after the x86-64 OP_DUP handler

  The post-read cursor and the opcode index belong to the current
  script. The two stack items can refer to another script entirely.

  Checked claims:
  * The operation counter advances while the index stays fixed.
  * The tokenizer, script, flags and caller frame survive the append.
-/


namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {old data g : Word} {slots size n : Nat} {live : Word → Prop} {heap : Memory}
    {s t : State} {pk : List UInt8}
variable {u w : State} {bytes sig rest : List UInt8} {pos start cap count : Nat}
  {bp ra pair alt script sigCap index ordinal : Word} {token : Script.Token}

/-- The state at the linked Step depth test, with the tokenizer
already advanced by one byte and the old stack prefix preserved. -/
structure DupAfter (live : Word → Prop) (m : Memory)
    (old fs vm main bp ra g data index : Word) (bytes : List UInt8)
    (pos cap d count : Nat) (ordinal ptr len limit : Word) (t u w : State) : Prop where
  /-- The checked opcode method has returned to Step. -/
  back : DupBack u.mem (child old) fs vm g main (count + 1) d 1003 ptr len limit w
  /-- The current script remains selected. -/
  context : PushContext w.mem vm index
  /-- The flag word, P2SH marker and witness program pointer survive. -/
  control : PushControl vm t.mem w.mem
  /-- The active tokenizer has consumed only the OP_DUP. -/
  next : Input w.mem (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
    btcdAMD64Barrier bytes (pos + 1) cap
  /-- The tokenizer error data word is still zero. -/
  err : readLE w.mem (vm + 256) 8 = 0
  /-- The tokenizer has reached the current opcode ordinal. -/
  current : (readLE w.mem (vm + 208) 4).truncate 32 = ordinal.truncate 32
  /-- The engine has yet to increment its opcode index. -/
  position : readLE w.mem (vm + 160) 8 = ordinal
  /-- The opcode charged exactly one operation. -/
  charged : readLE w.mem (vm + 376) 8 = word (count + 1)
  /-- All three saved return links and the receiver survive. -/
  saved : SavedCalls w.mem (child old) vm bp ra
  /-- The script and other protected caller data survive. -/
  kept : Preserved live old 296 m w.mem
  /-- The full original stack prefix remains available. -/
  previous : ∀ off k : Nat, off + k ≤ 24 * (d + 1) →
    readLE w.mem (main + word off) k = readLE t.mem (main + word off) k

/-- The checked token read followed by a completed DupN dispatch
preserves the active script and all caller and control fields needed
by the continuation in Step. -/
theorem DupBack.after {sigLen limit : Word}
    (done : DupBack u.mem (child old) fs vm g main (count + 1) d 1003 ptr len limit w)
    (charge : readLE w.mem (vm + 376) 8 = word (count + 1))
    (ready : PushReady live m old fs vm main bp ra g data index bytes pos capacity.toNat
      (d + 1) ordinal (word count) t)
    (path : ReadOpcode p t (child old) vm data bytes pos capacity.toNat dupToken rest
      ordinal (word count) u)
    (h : Success p live old fs vm pair m r script sigLen sigCap main alt s)
    (env : Setup p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (space : PushSpace p (child old) vm main data bytes.length (d + 1) 1003)
    (deep : DupFrame p live old vm main 1003)
    (free : StackClear live old) (gap : DisjointRead (child old) 440 vm 440)
    (keep : Preserved live old 296 m u.mem) :
    DupAfter live m old fs vm main bp ra g data index bytes pos capacity.toNat d count
      ordinal ptr len limit t u w := by
  obtain ⟨saved, err⟩ := path.savedAfter ready.saved gap
  obtain ⟨links, kept⟩ := done.saved h space deep free gap saved keep
  obtain ⟨fields, before, _⟩ := path.dupContext gap ready.context ready.header
  have prior := done.previous path space deep
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, input, cur, idx, _⟩ := path
  have field (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440)
      (cnt : ∀ i : Fin k, 8 ≤ (off + word i.val - 376).toNat)
      (dep : ∀ i : Fin k, 8 ≤ (off + word i.val - 296).toNat) :
      readLE w.mem (vm + off) k = readLE u.mem (vm + off) k := by
    have outside : DisjointRead (child old) 440 (vm + off) k := by
      simpa using gap.field off.toNat k fits
    exact done.read (fun i hi => le_trans (by decide) (outside i hi))
      (by simpa using deep.engine.field off.toNat k fits) (DisjointRead.atOffsets vm cnt)
      (DisjointRead.atOffsets vm dep)
      (by simpa [StackPush.slot, word] using
        (space.away.storeField _ _ space.fits).field off.toNat k fits)
  refine ⟨done, ?_, before.trans ?_, ⟨⟨?_, ?_, ?_, ?_⟩, image.afterTables ctx.outside kept, ?_,
    ?_, (env.after kept).disabled⟩, ?_, ?_, ?_, charge, links, kept, prior⟩
  · simp (disch := decide) only [PushContext, field]
    exact fields
  · simp (disch := decide) only [PushControl, field, and_self]
  · exact (field 176 8 (by decide) (by decide) (by decide)).trans input.view.basePtr
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide) (by decide)]
    simpa [BitVec.add_assoc] using input.view.size
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide) (by decide)]
    simpa [BitVec.add_assoc, show dupToken.byteSize = 1 by decide] using input.view.cursor
  · exact fun i hi => (kept.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi)
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide) (by decide)]
    simpa [BitVec.add_assoc] using input.capacity
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide) (by decide)]
    simpa [BitVec.add_assoc] using input.clear
  · exact (field 256 8 (by decide) (by decide) (by decide)).trans (err.trans ready.err)
  · rw [field _ _ (by decide) (by decide) (by decide), cur]
  rw [field _ _ (by decide) (by decide) (by decide), idx]

end BtcLean.Impl.ISA.X86.Execute
