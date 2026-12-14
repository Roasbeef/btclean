import BtcLean.Impl.ISA.X86.EngineParsing
import BtcLean.Impl.ISA.X86.ParseComplete

/-!
  # Passing a complete Go script slice to the x86-64 parser

  Each constructor iteration reloads the capacity from the actual
  slice header. A push uses that value when computing its payload.
  The parser image and original script bytes survive the allocations
  and both loop spills.

  Checked claims:
  * The linked parser call on any complete, bounded script returns
    nil, preserving the constructor frame outside the child slots.
  * Both the cursor and index advance on a checked path.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 16384

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {g sp data : Word}
  {bytes : List UInt8}

/-- A represented script in a valid Go slice which parses to the end.
The code, guard and live tables are shared by both iterations. -/
structure ParseInput (p : Permissions) (live : Word → Prop) (m : Memory) (sp g data cap : Word)
    (bytes : List UInt8) : Prop where
  /-- Both linked functions have the needed permissions and separation. -/
  access : Parse.CompleteAccess p (child sp) g data bytes
  /-- The script and opcode metadata are outside the constructor. -/
  outside : OutsideTables sp 296 data bytes.length
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The script bytes are live through allocation. -/
  backing : Span live data bytes.length
  /-- The original memory holds the represented script. -/
  contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec
  /-- The script fits within its capacity. -/
  fits : bytes.length ≤ cap.toNat
  /-- The Go capacity is a nonnegative signed integer. -/
  limit : cap.toNat < 2 ^ 63
  /-- The independent token reader accounts for every script byte. -/
  valid : Spend.Parses bytes

variable {cap : Word}

/-- The reached parser call returns a nil error through the link
pushed by NewEngine, retaining the loop state. -/
theorem ParseInput.run {cursor fs : Word} {i : Nat} {s : State}
    (ctx : ParseInput p live m sp g data cap bytes) (image : ParserImage p live m sp g)
    (env : Setup p live sp m)
    (kept : Preserved live sp 296 m heap) (limit : bytes.length ≤ 10000)
    (req : ParseRequest heap sp g fs cursor data (word bytes.length) cap i s) :
    Returns p s (fun t => t.pc = btcdAMD64NewEngineBase + 1212 ∧ t.regs 4 = sp + 8 ∧
      t.regs 5 = sp + 192 ∧ t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ AfterParseAt true sp cursor i heap t.mem) := by
  have link := req.saved.1
  obtain ⟨pc, rs, f, out, tls⟩ := s
  obtain ⟨dest, stack, base, thread, seg, lo, hi, version, ptr, len, capacity, mem⟩ := req
  dsimp only at dest stack base thread seg lo hi version ptr len capacity mem link
  subst pc out tls
  have prev := kept.trans (Core.Heap.of_framed (saveIteration_framed heap sp cursor i))
  have size : bytes.length < 2 ^ 31 := by omega
  have top : rs 4 = child sp + 232 := stack.trans (child_top sp).symm
  have guard : (readLE (saveIteration heap sp cursor i) (rs 14 + 16) 8).toNat <
      (child sp).toNat := by
    rw [thread, prev _ _ image.guard image.apart]
    exact image.room
  have access : Parse.CompleteAccess p (child sp) (rs 14) (rs 3) bytes := by
    rw [thread, ptr]
    exact ctx.access
  obtain ⟨before, after, path, ret, last, ⟨back, rsp, bp, tg, segment, low, high, zero, nil⟩,
    saved⟩ :=
    Parse.returns_complete (f := f) (fs := fs) access (image.parser.after prev).1
      (image.next.after prev).1 top version len lo hi (by rw [child_top, link]; decide)
      guard (env.after prev).disabled
      (by
        intro j hj
        rw [ptr]
        exact (prev.byte ctx.backing ctx.outside.1 hj).trans (ctx.contents j hj))
      (image.afterTables ctx.outside prev) size
      (by rw [capacity]; exact ctx.fits) (by rw [capacity]; exact ctx.limit) ctx.valid
  rw [child_top, link] at back
  have restore : child sp + 240 = sp + 8 := by
    rw [← show child sp + 232 + 8 = child sp + 240 by rw [BitVec.add_assoc]; rfl, child_top]
  exact ⟨before, after, path, ret, last, back, rsp.trans restore, bp.trans base,
    tg.trans thread, segment, low, high, zero, nil, saved⟩

/-- A complete script in a valid slice passes the linked size check,
parser call and loop reloads within the constructor. -/
theorem ParseInput.step {args : Nat → Word}
    (ctx : ParseInput p live m sp (args 14) data cap bytes)
    (image : ParserImage p live m sp (args 14)) (env : Setup p live sp m) :
    ParseStep true p live m sp args data cap bytes :=
  stepOfReturn (record := true) env (fun kept limit req => ctx.run image env kept limit req)

end BtcLean.Impl.ISA.X86.NewEngine
