@echo off
chcp 65001 >nul
cd /d "%~dp0"
rem First run asks for the dashboard token once and keeps it in token.txt next to this file.
if exist token.txt goto have
set /p TOKEN=Dashboard token (paste, Enter - asked only once): 
>token.txt echo %TOKEN%
:have
set /p TOKEN=<token.txt
if "%TOKEN%"=="" (
  echo token.txt is empty. Delete it and run again.
  pause
  exit /b 1
)
python -c "import playwright" >nul 2>&1 || (pip install playwright && python -m playwright install firefox)
rem the token is handed over in the environment (DASH_TOKEN), not on the command line
set "DASH_TOKEN=%TOKEN%"
python violet_read.py --server https://hcw.up.railway.app --all --launch --loop 20
pause
