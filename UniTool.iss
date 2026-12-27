; Установщик UniTool для Inno Setup.
; Положи этот файл в одну папку с unitool.exe и нажми F9.

[Setup]
; AppId — "паспорт" программы. Не меняй его в новых версиях.
AppId={{E37877B1-8490-49B8-BE22-5368365673A2}
AppName=UniTool
AppVersion=2.0
; Ставим только для тебя, права администратора не нужны
PrivilegesRequired=lowest
DefaultDirName={autopf}\UniTool
DefaultGroupName=UniTool
; Куда положить готовый установщик и как его назвать
OutputDir=Output
OutputBaseFilename=UniTool_Setup
UninstallDisplayIcon={app}\unitool.exe
; Не даст обновить или удалить, пока программа запущена (в том числе в трее)
AppMutex=UniTool_SingleInstance
Compression=lzma2
SolidCompression=yes
WizardStyle=modern

[Languages]
Name: "ru"; MessagesFile: "compiler:Languages\Russian.isl"

[Tasks]
Name: "desktopicon"; Description: "Создать ярлык на рабочем столе"

[Files]
Source: "unitool.exe"; DestDir: "{app}"; Flags: ignoreversion

[Icons]
Name: "{group}\UniTool"; Filename: "{app}\unitool.exe"
Name: "{autodesktop}\UniTool"; Filename: "{app}\unitool.exe"; Tasks: desktopicon

[Run]
Filename: "{app}\unitool.exe"; Description: "Запустить UniTool"; Flags: nowait postinstall skipifsilent
